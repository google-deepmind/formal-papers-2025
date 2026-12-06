module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Muhammad Aamir Ali, Yanrong An,
   "New Interval Calculus with Application to Interval Differential Equations", arXiv:2511.21696
   (v1), https://arxiv.org/abs/2511.21696. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2511_21696.Arithmetic

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Positivity

/-!
# Hilbert Space Structure on `RI` and Linear Isometry with `EuclideanSpace ℝ (Fin 2)`

This module formalizes Subsection 2.4 of Liu, Ali, and An, *New Interval Calculus with Application
to Interval Differential Equations* (`arXiv:2511.21696v1`):

- Distance, norm,
  inner product, and completeness, constructing `NormedAddCommGroup RI`, `InnerProductSpace ℝ
  RI`, and
  `CompleteSpace RI`.
- Canonical linear isometry equivalence `RI.toEuclidean : RI ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`
  given by `\bar a ↦ (a_c, \ln a_w)` (`!₂[a.c, Real.log a.w]`).
- Convergence characterization, repaired parallelogram law, and
  multiplicative norm bound `‖a * b‖ ≤ ‖a‖ * ‖b‖`.

## Main declarations

- `Papers.arxiv_2511_21696.RI.instNormedAddCommGroup`,
  `RI.instInnerProductSpace`, `RI.instCompleteSpace`, `RI.toEuclidean`.
- `Papers.arxiv_2511_21696.RI.dist_eq_sqrt`, `RI.norm_eq_sqrt`, `RI.inner_eq`,
  `RI.inner_eq_polarization`, `RI.parallelogram_law`, `RI.tendsto_iff_c_w`,
  `RI.norm_mul_le`, `RI.isBoundedBilinearMap_mul`.

## Source correspondence

Corresponds to `New_interval_operator.tex` (L966–1136):
- L977–982: `RI.instModuleReal`.
- `\label{dist}`–`\label{p32}` (L988–1000): `RI.dist_eq_sqrt`, metric properties.
- `\label{norm}`–`\label{thm3.2}` (L1013–1033): `RI.norm_eq_sqrt`, `RI.instNormedAddCommGroup`.
- `\label{law}` (L1035–1045): repaired parallelogram law `RI.parallelogram_law`.
- `\label{thmlim}`–`\label{thm3.3}` (L1052–1091): `RI.tendsto_iff_c_w`, `RI.instCompleteSpace`.
- `\label{IPd}`–`\label{thm3.5}` (L1101–1135): `RI.inner_eq`, `RI.inner_eq_polarization`,
  `RI.instInnerProductSpace`, `RI.toEuclidean`.

## Formalization Notes

- Lemma `\label{law}` (L1035): states `2 * ‖a‖ + 2 * ‖b‖ = ‖a + b‖^2 + ‖a - b‖^2`, omitting
  the squares on the left-hand side norms. Repaired in `RI.parallelogram_law` as
  `2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 = ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2` (counterexample in
  `ErrataCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2511_21696

open Real Filter
open scoped InnerProductSpace RealInnerProductSpace Topology

noncomputable section

namespace RI

/-- Inner product core `⟪a, b⟫ = a.c * b.c + log a.w * log b.w` on `RI`. -/
@[instance_reducible, expose]
def innerCore : InnerProductSpace.Core ℝ RI where
  inner a b := a.c * b.c + Real.log a.w * Real.log b.w
  conj_inner_symm a b := by simp [mul_comm]
  re_inner_nonneg a := by
    simpa [RCLike.re_to_real] using
      add_nonneg (mul_self_nonneg a.c) (mul_self_nonneg (Real.log a.w))
  definite a h := by
    have h1 : a.c ^ 2 = 0 := by nlinarith [sq_nonneg a.c, sq_nonneg (Real.log a.w)]
    have h2 : (Real.log a.w) ^ 2 = 0 := by nlinarith [sq_nonneg a.c, sq_nonneg (Real.log a.w)]
    have hc : a.c = 0 := sq_eq_zero_iff.mp h1
    have hw : Real.log a.w = 0 := sq_eq_zero_iff.mp h2
    have hwp : a.w = 1 := (Real.log_eq_zero.mp hw).elim (fun h0 ↦ absurd h0 a.w_ne_zero)
      (fun h' ↦ h'.elim id (fun hm ↦ by linarith [a.w_pos]))
    exact ext_cr (by simpa using hc) (by simpa using hwp)
  add_left a b c := by
    rw [add_c, add_log_w]
    ring
  smul_left a b r := by
    simp only [RCLike.conj_to_real]
    rw [smul_c, smul_log_w]
    ring

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup RI :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ RI _ _ _ innerCore

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ RI where
  norm_smul_le r a := by
    change Real.sqrt (RCLike.re (innerCore.inner (r • a) (r • a))) ≤
      ‖r‖ * Real.sqrt (RCLike.re (innerCore.inner a a))
    have hr : Real.sqrt (RCLike.re (innerCore.inner (r • a) (r • a))) =
        ‖r‖ * Real.sqrt (RCLike.re (innerCore.inner a a)) := by
      change Real.sqrt ((r • a).c * (r • a).c + Real.log (r • a).w * Real.log (r • a).w) =
        ‖r‖ * Real.sqrt (a.c * a.c + Real.log a.w * Real.log a.w)
      rw [smul_c, smul_log_w]
      have hsq : r * a.c * (r * a.c) + r * Real.log a.w * (r * Real.log a.w) =
          r ^ 2 * (a.c * a.c + Real.log a.w * Real.log a.w) := by ring
      rw [hsq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
    exact hr.le
  inner := innerCore.inner
  norm_sq_eq_re_inner a := by
    change Real.sqrt (RCLike.re (innerCore.inner a a)) ^ 2 = RCLike.re (innerCore.inner a a)
    exact Real.sq_sqrt (innerCore.re_inner_nonneg a)
  conj_inner_symm := innerCore.conj_inner_symm
  add_left := innerCore.add_left
  smul_left := innerCore.smul_left

theorem inner_eq (a b : RI) : ⟪a, b⟫_ℝ = a.c * b.c + Real.log a.w * Real.log b.w := rfl

theorem norm_sq_eq (a : RI) : ‖a‖ ^ 2 = a.c ^ 2 + (Real.log a.w) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, sq, sq]

theorem norm_eq_sqrt (a : RI) : ‖a‖ = Real.sqrt (a.c ^ 2 + (Real.log a.w) ^ 2) := by
  rw [← norm_sq_eq, Real.sqrt_sq (norm_nonneg a)]

theorem dist_eq_sqrt (a b : RI) :
    dist a b = Real.sqrt ((a.c - b.c) ^ 2 + (Real.log a.w - Real.log b.w) ^ 2) := by
  rw [dist_eq_norm, norm_eq_sqrt, sub_c, sub_log_w]

theorem dist_sq_eq (a b : RI) :
    dist a b ^ 2 = (a.c - b.c) ^ 2 + (Real.log a.w - Real.log b.w) ^ 2 := by
  rw [dist_eq_sqrt, Real.sq_sqrt (by positivity)]

theorem norm_eq_dist_zero (a : RI) : ‖a‖ = dist a 0 := by simp

/-- Polarization identity:
`⟪a, b⟫_ℝ = (1 / 4) * (‖a + b‖ ^ 2 - ‖a - b‖ ^ 2)`. -/
theorem inner_eq_polarization (a b : RI) :
    ⟪a, b⟫_ℝ = (1 / 4 : ℝ) * (‖a + b‖ ^ 2 - ‖a - b‖ ^ 2) := by
  rw [inner_eq, norm_sq_eq, norm_sq_eq, add_c, add_log_w, sub_c, sub_log_w]
  ring

/-- Repaired Lemma `\label{law}`: parallelogram identity on `RI`. -/
theorem parallelogram_law (a b : RI) :
    2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 = ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 := by
  linarith [parallelogram_law_with_norm ℝ a b]

/-- Linear isometry equivalence `RI ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` sending
`a ↦ !₂[a.c, Real.log a.w]`. -/
@[expose]
def toEuclidean : RI ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun a := !₂[a.c, Real.log a.w]
  invFun v := ofCR (v 0) (Real.exp (v 1)) (Real.exp_pos _)
  map_add' a b := by
    ext i
    fin_cases i <;> simp [Real.log_mul a.w_ne_zero b.w_ne_zero]
  map_smul' r a := by
    ext i
    fin_cases i <;> simp [Real.log_rpow a.w_pos]
  left_inv a := by
    apply ext_cr <;> simp [Real.exp_log a.w_pos]
  right_inv v := by
    ext i
    fin_cases i <;> simp
  norm_map' a := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, norm_eq_sqrt]
    simp

@[simp]
theorem toEuclidean_apply (a : RI) : toEuclidean a = !₂[a.c, Real.log a.w] := rfl

@[simp]
theorem toEuclidean_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    toEuclidean.symm v = ofCR (v 0) (Real.exp (v 1)) (Real.exp_pos _) := rfl

/-- Theorem `\label{thm3.3}` / `\label{thm3.5}`: `RI` is a complete normed (Hilbert) space. -/
noncomputable instance instCompleteSpace : CompleteSpace RI :=
  (completeSpace_iff_isComplete_range toEuclidean.isometry.isUniformInducing).mpr (by
    rw [toEuclidean.surjective.range_eq]
    exact isComplete_univ)

noncomputable instance instProperSpace : ProperSpace RI where
  isCompact_closedBall x r := by
    rw [← toEuclidean.isometry.preimage_closedBall]
    exact toEuclidean.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)

/-- Continuous real-linear coordinate projection `a ↦ a.c` on `RI`. -/
@[expose]
def cCLM : RI →L[ℝ] ℝ where
  toFun := RI.c
  map_add' := add_c
  map_smul' := smul_c
  cont := (EuclideanSpace.proj (0 : Fin 2)).continuous.comp toEuclidean.continuous

/-- Continuous real-linear coordinate projection `a ↦ Real.log a.w` on `RI`. -/
@[expose]
def logwCLM : RI →L[ℝ] ℝ where
  toFun a := Real.log a.w
  map_add' := add_log_w
  map_smul' := smul_log_w
  cont := (EuclideanSpace.proj (1 : Fin 2)).continuous.comp toEuclidean.continuous

@[simp]
theorem cCLM_apply (a : RI) : cCLM a = a.c := rfl

@[simp]
theorem logwCLM_apply (a : RI) : logwCLM a = Real.log a.w := rfl

/-- Continuous linear isomorphism `RI ≃L[ℝ] ℝ × ℝ` via `a ↦ (a.c, Real.log a.w)`. -/
@[expose]
def toProdCLE : RI ≃L[ℝ] ℝ × ℝ where
  toFun a := (a.c, Real.log a.w)
  invFun p := ofCR p.1 (Real.exp p.2) (Real.exp_pos _)
  map_add' a b := by ext <;> simp [Real.log_mul a.w_ne_zero b.w_ne_zero]
  map_smul' r a := by ext <;> simp [Real.log_rpow a.w_pos]
  left_inv a := by apply ext_cr <;> simp [Real.exp_log a.w_pos]
  right_inv p := by ext <;> simp
  continuous_toFun := cCLM.continuous.prodMk logwCLM.continuous
  continuous_invFun := by
    have hcomp :
        (fun p : ℝ × ℝ ↦
          toEuclidean.symm ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2])) =
        fun p : ℝ × ℝ ↦ ofCR p.1 (Real.exp p.2) (Real.exp_pos _) := by
      ext p <;> simp
    rw [← hcomp]
    refine toEuclidean.symm.continuous.comp
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_)
    exact continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]

@[simp]
theorem toProdCLE_apply (a : RI) : toProdCLE a = (a.c, Real.log a.w) := rfl

@[simp]
theorem toProdCLE_symm_apply (p : ℝ × ℝ) :
    toProdCLE.symm p = ofCR p.1 (Real.exp p.2) (Real.exp_pos _) := rfl

/-- Coordinatewise characterization of convergence in `RI`, generalized to any
filter `ℱ`. -/
theorem tendsto_iff_c_w {α : Type*} {ℱ : Filter α} {f : α → RI} {L : RI} :
    Tendsto f ℱ (𝓝 L) ↔
      Tendsto (fun x ↦ (f x).c) ℱ (𝓝 L.c) ∧ Tendsto (fun x ↦ (f x).w) ℱ (𝓝 L.w) := by
  have heq : Tendsto f ℱ (𝓝 L) ↔
      Tendsto (fun x ↦ toProdCLE (f x)) ℱ (𝓝 (toProdCLE L)) := by
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_toHomeomorph] using
      toProdCLE.toHomeomorph.isInducing.tendsto_nhds_iff (f := f) (l := ℱ) (y := L)
  rw [heq]
  simp only [toProdCLE_apply, Prod.tendsto_iff]
  refine ⟨fun ⟨hc, hlog⟩ ↦ ⟨hc, ?_⟩, fun ⟨hc, hw⟩ ↦ ⟨hc, ?_⟩⟩
  · have hexp := (Real.continuous_exp.tendsto (Real.log L.w)).comp hlog
    simpa only [Function.comp_def, Real.exp_log (f _).w_pos, Real.exp_log L.w_pos] using hexp
  · exact (Real.continuousAt_log L.w_ne_zero).tendsto.comp hw

/-- Sequential convergence theorem `\label{thmlim}`: `a_n → a` in `RI` iff `(a_n)_c → a_c` and
`(a_n)_w → a_w`. -/
theorem tendsto_seq_iff_c_w (a : ℕ → RI) (L : RI) :
    Tendsto a atTop (𝓝 L) ↔
      Tendsto (fun n ↦ (a n).c) atTop (𝓝 L.c) ∧ Tendsto (fun n ↦ (a n).w) atTop (𝓝 L.w) :=
  tendsto_iff_c_w

/-- Submultiplicativity of the norm on `RI`: `‖a * b‖ ≤ ‖a‖ * ‖b‖`. -/
theorem norm_mul_le (a b : RI) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_pow, norm_sq_eq, norm_sq_eq, norm_sq_eq, mul_c, mul_log_w]
  nlinarith [sq_nonneg (a.c * Real.log b.w), sq_nonneg (Real.log a.w * b.c)]

/-- Multiplication on `RI` is a continuous bilinear map with bound `1`. -/
theorem isBoundedBilinearMap_mul : IsBoundedBilinearMap ℝ (fun p : RI × RI ↦ p.1 * p.2) where
  add_left := add_mul
  smul_left := smul_mul_assoc
  add_right := mul_add
  smul_right := mul_smul_comm
  bound := ⟨1, one_pos, fun a b ↦ by simpa using norm_mul_le a b⟩

end RI

end

end Papers.arxiv_2511_21696

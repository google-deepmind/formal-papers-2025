module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Werner, Jochen Schmid, Lorenz T.
   Biegler, Michael Bortz, "An equation-based batch distillation simulation to evaluate the
   effect of multiplicities in thermodynamic activity coefficients", arXiv:2506.21483v1,
   https://arxiv.org/abs/2506.21483v1, DOI: https://doi.org/10.1016/j.fluid.2025.114465. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Copyright (c) 2026 The Formal Papers contributors. All rights reserved. Apache-2.0 LICENSE. -/

public import Papers.arxiv_2506_21483.JacobianHelpers

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# $C^2$ Thermodynamic Submodel Regularity and `aebalVal` Vapor-Shift Helpers

Twice continuous differentiability (`LawsC2On`) of the thermodynamic submodels on open domains,
differentiability of first partial derivatives, `aVec`, `bScalar`, and `aebalVal`, and
vapor-stream perturbation identities for `totMoleVal`, `enthVal`, and `aebalVal`.

## Main declarations

* `Papers.arxiv_2506_21483.LawsC2On`, `Papers.arxiv_2506_21483.lawsC2On_iff`,
  `Papers.arxiv_2506_21483.LawsC2On.toLawsC1On`: $C^2$ thermodynamic submodel regularity on
  open domains and downgrade to `LawsC1On`.
* `Papers.arxiv_2506_21483.differentiableAt_partialPvle_of_mem`,
  `Papers.arxiv_2506_21483.differentiableAt_partialTvle_of_mem`,
  `Papers.arxiv_2506_21483.differentiableAt_partialXvle_of_mem`,
  `Papers.arxiv_2506_21483.differentiableAt_partialThl_of_mem`,
  `Papers.arxiv_2506_21483.differentiableAt_partialXhl_of_mem`,
  `Papers.arxiv_2506_21483.differentiableAt_aVec_of_mem`,
  `Papers.arxiv_2506_21483.differentiableAt_bScalar_of_mem`,
  `Papers.arxiv_2506_21483.differentiableAt_aebalVal_of_mem`,
  `Papers.arxiv_2506_21483.differentiableAt_aebalVal_assembled`: differentiability of first
  partial derivatives, `aVec`, `bScalar`, and `aebalVal`.
* `Papers.arxiv_2506_21483.revFin_val`, `Papers.arxiv_2506_21483.revFin_head`,
  `Papers.arxiv_2506_21483.totMoleVal_update_gt`,
  `Papers.arxiv_2506_21483.enthVal_update_gt`,
  `Papers.arxiv_2506_21483.totMoleVal_add_single_vapor`,
  `Papers.arxiv_2506_21483.enthVal_add_single_vapor`,
  `Papers.arxiv_2506_21483.aebalVal_update_gt`,
  `Papers.arxiv_2506_21483.aebalVal_add_single_vapor`: stage-reversal and single-vapor
  perturbation identities for `totMoleVal`, `enthVal`, and `aebalVal`.

## Source correspondence

* `paper.tex` (`arXiv:2506.21483v1`): Section 2.2 (`ass:submodels`), Appendix A.2
  (`(1231)-(1273)`), and Appendix A.5.3 (`lm:Jacobian-upper-triangular,y-sum-differentiation`,
  `prop:regularity-of-alternative-system`, eqs. `(1619)-(1686)`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2506_21483

open BigOperators
open scoped ContDiff

/-! ### 1. $C^2$ Submodel Regularity and Differentiability of `aebalVal` -/

section SubmodelC2Calculus

variable {C : ℕ}

/-- Twice continuously differentiable thermodynamic submodels on open domains `Ufvle`, `Ufhl`,
`Ufhv`, and `Ufhold`. -/
@[expose] def LawsC2On (laws : ColumnLaws C)
    (Ufvle : Set (ℝ × ℝ × (Fin C → ℝ)))
    (Ufhl Ufhv : Set (ℝ × (Fin C → ℝ)))
    (Ufhold : Set ℝ) : Prop :=
  IsOpen Ufvle ∧ IsOpen Ufhl ∧ IsOpen Ufhv ∧ IsOpen Ufhold ∧
  (∀ i, ContDiffOn ℝ 2 (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ laws.fvle i q.1 q.2.1 q.2.2) Ufvle) ∧
  ContDiffOn ℝ 2 (fun q : ℝ × (Fin C → ℝ) ↦ laws.fhl q.1 q.2) Ufhl ∧
  ContDiffOn ℝ 2 (fun q : ℝ × (Fin C → ℝ) ↦ laws.fhv q.1 q.2) Ufhv ∧
  ContDiffOn ℝ 2 laws.fhold Ufhold

lemma lawsC2On_iff (laws : ColumnLaws C)
    (Ufvle : Set (ℝ × ℝ × (Fin C → ℝ)))
    (Ufhl Ufhv : Set (ℝ × (Fin C → ℝ)))
    (Ufhold : Set ℝ) :
    LawsC2On laws Ufvle Ufhl Ufhv Ufhold ↔
      IsOpen Ufvle ∧ IsOpen Ufhl ∧ IsOpen Ufhv ∧ IsOpen Ufhold ∧
      (∀ i, ContDiffOn ℝ 2
        (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ laws.fvle i q.1 q.2.1 q.2.2) Ufvle) ∧
      ContDiffOn ℝ 2 (fun q : ℝ × (Fin C → ℝ) ↦ laws.fhl q.1 q.2) Ufhl ∧
      ContDiffOn ℝ 2 (fun q : ℝ × (Fin C → ℝ) ↦ laws.fhv q.1 q.2) Ufhv ∧
      ContDiffOn ℝ 2 laws.fhold Ufhold := by rfl

/-- Downgrade `C^2` thermodynamic submodel regularity to `C^1`. -/
lemma LawsC2On.toLawsC1On {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))}
    {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) :
    LawsC1On laws Ufvle Ufhl Ufhv Ufhold := by
  rw [lawsC1On_iff]
  have h12 : (1 : ℕ∞ω) ≤ 2 := one_le_two
  exact ⟨hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2.1,
    fun i ↦ (hc2.2.2.2.2.1 i).of_le h12,
    hc2.2.2.2.2.2.1.of_le h12,
    hc2.2.2.2.2.2.2.1.of_le h12,
    hc2.2.2.2.2.2.2.2.of_le h12⟩

private lemma differentiableAt_fderiv_eval_of_contDiffOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (v : E) (heq : ∀ q ∈ U, g q = fderiv ℝ f q v) {q₀ : E} (hq₀ : q₀ ∈ U) :
    DifferentiableAt ℝ g q₀ := by
  have h2 : (1 : ℕ∞ω) + 1 ≤ 2 := by norm_num
  have hd : DifferentiableAt ℝ (fun q ↦ fderiv ℝ f q v) q₀ :=
    (((hf.fderiv_of_isOpen hU h2).clm_apply contDiffOn_const).differentiableOn
      one_ne_zero).differentiableAt (hU.mem_nhds hq₀)
  exact hd.congr_of_eventuallyEq (Filter.Eventually.mono (hU.mem_nhds hq₀) heq)

/-- Differentiability of `\partial_P f_{vle,i}` on `Ufvle` under `LawsC2On`. -/
lemma differentiableAt_partialPvle_of_mem {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))}
    {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) {P T : ℝ} {x : Fin C → ℝ}
    (hmem : (P, T, x) ∈ Ufvle) (i : Fin C) :
    DifferentiableAt ℝ
      (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ partialPvle laws i q.1 q.2.1 q.2.2) (P, T, x) :=
  differentiableAt_fderiv_eval_of_contDiffOn hc2.1 (hc2.2.2.2.2.1 i) (1, 0, 0)
    (fun _ hq ↦ partialPvle_eq_fderiv hc2.toLawsC1On hq i) hmem

/-- Differentiability of `\partial_T f_{vle,i}` on `Ufvle` under `LawsC2On`. -/
lemma differentiableAt_partialTvle_of_mem {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))}
    {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) {P T : ℝ} {x : Fin C → ℝ}
    (hmem : (P, T, x) ∈ Ufvle) (i : Fin C) :
    DifferentiableAt ℝ
      (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ partialTvle laws i q.1 q.2.1 q.2.2) (P, T, x) :=
  differentiableAt_fderiv_eval_of_contDiffOn hc2.1 (hc2.2.2.2.2.1 i) (0, 1, 0)
    (fun _ hq ↦ partialTvle_eq_fderiv hc2.toLawsC1On hq i) hmem

/-- Coordinatewise differentiability of `\partial_x f_{vle,i}` on `Ufvle` under `LawsC2On`. -/
lemma differentiableAt_partialXvle_of_mem {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))}
    {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) {P T : ℝ} {x : Fin C → ℝ}
    (hmem : (P, T, x) ∈ Ufvle) (i k : Fin C) :
    DifferentiableAt ℝ
      (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ partialXvle laws i q.1 q.2.1 q.2.2 k) (P, T, x) :=
  differentiableAt_fderiv_eval_of_contDiffOn hc2.1 (hc2.2.2.2.2.1 i) (0, 0, Pi.single k 1)
    (fun _ hq ↦ partialXvle_eq_fderiv hc2.toLawsC1On hq i k) hmem

/-- Differentiability of `\partial_T f_{hl}` on `Ufhl` under `LawsC2On`. -/
lemma differentiableAt_partialThl_of_mem {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))}
    {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) {T : ℝ} {x : Fin C → ℝ}
    (hmem : (T, x) ∈ Ufhl) :
    DifferentiableAt ℝ (fun q : ℝ × (Fin C → ℝ) ↦ partialThl laws q.1 q.2) (T, x) :=
  differentiableAt_fderiv_eval_of_contDiffOn hc2.2.1 hc2.2.2.2.2.2.1 (1, 0)
    (fun _ hq ↦ partialThl_eq_fderiv hc2.toLawsC1On hq) hmem

/-- Coordinatewise differentiability of `\partial_x f_{hl}` on `Ufhl` under `LawsC2On`. -/
lemma differentiableAt_partialXhl_of_mem {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))}
    {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) {T : ℝ} {x : Fin C → ℝ}
    (hmem : (T, x) ∈ Ufhl) (k : Fin C) :
    DifferentiableAt ℝ (fun q : ℝ × (Fin C → ℝ) ↦ partialXhl laws q.1 q.2 k) (T, x) :=
  differentiableAt_fderiv_eval_of_contDiffOn hc2.2.1 hc2.2.2.2.2.2.1 (0, Pi.single k 1)
    (fun _ hq ↦ partialXhl_eq_fderiv hc2.toLawsC1On hq k) hmem

/-- Differentiability of `aVec` on `Ufvle` and `Ufhl` whenever
`∑ i, partialTvle laws i P T x ≠ 0`. -/
lemma differentiableAt_aVec_of_mem {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))}
    {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) {P T : ℝ} {x : Fin C → ℝ}
    (hmemVle : (P, T, x) ∈ Ufvle) (hmemHl : (T, x) ∈ Ufhl)
    (hTvle : (∑ i : Fin C, partialTvle laws i P T x) ≠ 0) :
    DifferentiableAt ℝ
      (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ aVec laws q.1 q.2.1 q.2.2) (P, T, x) := by
  refine differentiableAt_pi.mpr fun k ↦ ?_
  simp_rw [aVec_apply]
  have hTx : DifferentiableAt ℝ (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ (q.2.1, q.2.2)) (P, T, x) :=
    differentiableAt_snd
  have hXhl : DifferentiableAt ℝ
      (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ partialXhl laws q.2.1 q.2.2 k) (P, T, x) :=
    DifferentiableAt.comp (g := fun q : ℝ × (Fin C → ℝ) ↦ partialXhl laws q.1 q.2 k)
      (P, T, x) (differentiableAt_partialXhl_of_mem hc2 hmemHl k) hTx
  have hThl : DifferentiableAt ℝ
      (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ partialThl laws q.2.1 q.2.2) (P, T, x) :=
    DifferentiableAt.comp (g := fun q : ℝ × (Fin C → ℝ) ↦ partialThl laws q.1 q.2)
      (P, T, x) (differentiableAt_partialThl_of_mem hc2 hmemHl) hTx
  have hXvle : DifferentiableAt ℝ
      (fun q : ℝ × ℝ × (Fin C → ℝ) ↦
        ∑ i : Fin C, partialXvle laws i q.1 q.2.1 q.2.2 k)
      (P, T, x) :=
    DifferentiableAt.fun_sum fun i _ ↦ differentiableAt_partialXvle_of_mem hc2 hmemVle i k
  have hTvleD : DifferentiableAt ℝ
      (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ ∑ i : Fin C, partialTvle laws i q.1 q.2.1 q.2.2)
      (P, T, x) :=
    DifferentiableAt.fun_sum fun i _ ↦ differentiableAt_partialTvle_of_mem hc2 hmemVle i
  have hInv : DifferentiableAt ℝ
      (fun q : ℝ × ℝ × (Fin C → ℝ) ↦
        (∑ i : Fin C, partialTvle laws i q.1 q.2.1 q.2.2)⁻¹)
      (P, T, x) :=
    DifferentiableAt.comp (g := fun y : ℝ ↦ y⁻¹) (P, T, x)
      (hasDerivAt_inv hTvle).differentiableAt hTvleD
  simp_rw [div_eq_mul_inv]
  exact hXhl.sub ((hThl.fun_mul hXvle).fun_mul hInv)

/-- Differentiability of `bScalar` on `Ufvle` and `Ufhl` whenever
`∑ i, partialTvle laws i P T x ≠ 0`. -/
lemma differentiableAt_bScalar_of_mem {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))}
    {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) {P T : ℝ} {x : Fin C → ℝ}
    (hmemVle : (P, T, x) ∈ Ufvle) (hmemHl : (T, x) ∈ Ufhl)
    (hTvle : (∑ i : Fin C, partialTvle laws i P T x) ≠ 0) :
    DifferentiableAt ℝ
      (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ bScalar laws q.1 q.2.1 q.2.2) (P, T, x) := by
  simp_rw [bScalar_def, div_eq_mul_inv]
  have hTx : DifferentiableAt ℝ (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ (q.2.1, q.2.2)) (P, T, x) :=
    differentiableAt_snd
  have hThl : DifferentiableAt ℝ
      (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ partialThl laws q.2.1 q.2.2) (P, T, x) :=
    DifferentiableAt.comp (g := fun q : ℝ × (Fin C → ℝ) ↦ partialThl laws q.1 q.2)
      (P, T, x) (differentiableAt_partialThl_of_mem hc2 hmemHl) hTx
  have hPvle : DifferentiableAt ℝ
      (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ ∑ i : Fin C, partialPvle laws i q.1 q.2.1 q.2.2)
      (P, T, x) :=
    DifferentiableAt.fun_sum fun i _ ↦ differentiableAt_partialPvle_of_mem hc2 hmemVle i
  have hTvleD : DifferentiableAt ℝ
      (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ ∑ i : Fin C, partialTvle laws i q.1 q.2.1 q.2.2)
      (P, T, x) :=
    DifferentiableAt.fun_sum fun i _ ↦ differentiableAt_partialTvle_of_mem hc2 hmemVle i
  have hInv : DifferentiableAt ℝ
      (fun q : ℝ × ℝ × (Fin C → ℝ) ↦
        (∑ i : Fin C, partialTvle laws i q.1 q.2.1 q.2.2)⁻¹)
      (P, T, x) :=
    DifferentiableAt.comp (g := fun y : ℝ ↦ y⁻¹) (P, T, x)
      (hasDerivAt_inv hTvle).differentiableAt hTvleD
  exact ((hThl.fun_neg).fun_mul hPvle).fun_mul hInv

/-- Differentiability of `aebalVal` in `(L, V, x, y, T)` on the open submodel domains whenever
`∑ i, partialTvle laws i P (T j) (x j) ≠ 0`. -/
lemma differentiableAt_aebalVal_of_mem {S : ℕ} {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))}
    {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) (eps P Q Tcond Pdot : ℝ)
    (n : Fin S → ℝ)
    {L : Fin (S - 1) → ℝ} {V : Fin S → ℝ} {x y : Fin S → Fin C → ℝ} {T : Fin S → ℝ}
    (j : Fin S)
    (hmemVle : (P, T j, x j) ∈ Ufvle)
    (hmemHl : ∀ k : Fin S, (T k, x k) ∈ Ufhl)
    (hmemHv : ∀ k : Fin S, (T k, y k) ∈ Ufhv)
    (hmemCond : ∀ k : Fin S, k.val ≠ 0 → ¬ k.val + 1 < S → (Tcond, y k) ∈ Ufhl)
    (hTvle : (∑ i : Fin C, partialTvle laws i P (T j) (x j)) ≠ 0) :
    DifferentiableAt ℝ
      (fun p : (Fin (S - 1) → ℝ) × (Fin S → ℝ) × (Fin S → Fin C → ℝ) ×
          (Fin S → Fin C → ℝ) × (Fin S → ℝ) ↦
        aebalVal laws eps P Q Tcond Pdot n p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 j)
      (L, V, x, y, T) := by
  let PType := (Fin (S - 1) → ℝ) × (Fin S → ℝ) × (Fin S → Fin C → ℝ) ×
    (Fin S → Fin C → ℝ) × (Fin S → ℝ)
  let p₀ : PType := (L, V, x, y, T)
  have hL : ∀ k, DifferentiableAt ℝ (fun p : PType ↦ p.1 k) p₀ :=
    differentiableAt_pi.mp differentiableAt_fst
  have hV : ∀ k, DifferentiableAt ℝ (fun p : PType ↦ p.2.1 k) p₀ :=
    differentiableAt_pi.mp (differentiableAt_fst.comp p₀ differentiableAt_snd)
  have hxVec : ∀ k, DifferentiableAt ℝ (fun p : PType ↦ p.2.2.1 k) p₀ :=
    differentiableAt_pi.mp
      (differentiableAt_fst.comp p₀ (differentiableAt_snd.comp p₀ differentiableAt_snd))
  have hx : ∀ k i, DifferentiableAt ℝ (fun p : PType ↦ p.2.2.1 k i) p₀ := fun k ↦
    differentiableAt_pi.mp (hxVec k)
  have hyVec : ∀ k, DifferentiableAt ℝ (fun p : PType ↦ p.2.2.2.1 k) p₀ :=
    differentiableAt_pi.mp (differentiableAt_fst.comp p₀
      (differentiableAt_snd.comp p₀ (differentiableAt_snd.comp p₀ differentiableAt_snd)))
  have hy : ∀ k i, DifferentiableAt ℝ (fun p : PType ↦ p.2.2.2.1 k i) p₀ := fun k ↦
    differentiableAt_pi.mp (hyVec k)
  have hT : ∀ k, DifferentiableAt ℝ (fun p : PType ↦ p.2.2.2.2 k) p₀ :=
    differentiableAt_pi.mp (differentiableAt_snd.comp p₀
      (differentiableAt_snd.comp p₀ (differentiableAt_snd.comp p₀ differentiableAt_snd)))
  have htot : DifferentiableAt ℝ (fun p : PType ↦ totMoleVal eps p.1 p.2.1 j) p₀ := by
    simp only [totMoleVal_def]
    split_ifs
    · exact (hL _).sub (hV j)
    · exact (differentiableAt_const _).sub (hV j)
    · exact (((hL _).sub (hV j)).sub (hL _)).add (hV _)
    · exact (((differentiableAt_const (-eps)).mul (hV j)).sub (hL _)).add (hV _)
    · exact (((differentiableAt_const (-eps)).mul (hV j)).sub
        (differentiableAt_const 0)).add (hV _)
  have hc1 := hc2.toLawsC1On
  have hfhl_stage : ∀ k,
      DifferentiableAt ℝ (fun p : PType ↦ laws.fhl (p.2.2.2.2 k) (p.2.2.1 k)) p₀ := fun k ↦
    DifferentiableAt.comp (g := fun q : ℝ × (Fin C → ℝ) ↦ laws.fhl q.1 q.2)
      p₀ (differentiableAt_fhl_of_mem hc1 (hmemHl k)) ((hT k).prodMk (hxVec k))
  have hfhv_stage : ∀ k,
      DifferentiableAt ℝ (fun p : PType ↦ laws.fhv (p.2.2.2.2 k) (p.2.2.2.1 k)) p₀ :=
    fun k ↦
      DifferentiableAt.comp (g := fun q : ℝ × (Fin C → ℝ) ↦ laws.fhv q.1 q.2)
        p₀ (differentiableAt_fhv_of_mem hc1 (hmemHv k)) ((hT k).prodMk (hyVec k))
  have hcomp : ∀ i, DifferentiableAt ℝ
      (fun p : PType ↦ compNumVal eps p.1 p.2.1 p.2.2.1 p.2.2.2.1 0 j i) p₀ := by
    intro i
    simp only [compNumVal_def]
    split_ifs
    · exact ((hL _).mul (((hx _ i).sub (hx j i)).sub (differentiableAt_const _))).sub
        ((hV j).mul (((hy j i).sub (hx j i)).sub (differentiableAt_const _)))
    · exact (differentiableAt_const 0).sub
        ((hV j).mul (((hy j i).sub (hx j i)).sub (differentiableAt_const _)))
    · exact (((hL _).mul (((hx _ i).sub (hx j i)).sub (differentiableAt_const _))).sub
        ((hV j).mul (((hy j i).sub (hx j i)).sub (differentiableAt_const _)))).add
        ((hV _).mul (((hy _ i).sub (hx j i)).sub (differentiableAt_const _)))
    · exact (((differentiableAt_const eps).mul (hV j)).mul
        (((hx j i).add (differentiableAt_const _)).sub (hy j i))).add
        ((hV _).mul (((hy _ i).sub (hx j i)).sub (differentiableAt_const _)))
  have haVec : DifferentiableAt ℝ
      (fun p : PType ↦ aVec laws P (p.2.2.2.2 j) (p.2.2.1 j)) p₀ :=
    DifferentiableAt.comp
      (g := fun q : ℝ × ℝ × (Fin C → ℝ) ↦ aVec laws q.1 q.2.1 q.2.2) p₀
      (differentiableAt_aVec_of_mem hc2 hmemVle (hmemHl j) hTvle)
      ((differentiableAt_const P).prodMk ((hT j).prodMk (hxVec j)))
  have hb : DifferentiableAt ℝ
      (fun p : PType ↦ bScalar laws P (p.2.2.2.2 j) (p.2.2.1 j)) p₀ :=
    DifferentiableAt.comp
      (g := fun q : ℝ × ℝ × (Fin C → ℝ) ↦ bScalar laws q.1 q.2.1 q.2.2) p₀
      (differentiableAt_bScalar_of_mem hc2 hmemVle (hmemHl j) hTvle)
      ((differentiableAt_const P).prodMk ((hT j).prodMk (hxVec j)))
  have henth : DifferentiableAt ℝ
      (fun p : PType ↦
        enthVal laws eps Q Tcond p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 j) p₀ := by
    simp only [enthVal_def]
    split_ifs with hj0 _ hjS _
    · exact (((hL _).mul (hfhl_stage _)).sub ((hV j).mul (hfhv_stage j))).add
        (differentiableAt_const Q)
    · exact ((differentiableAt_const 0).sub ((hV j).mul (hfhv_stage j))).add
        (differentiableAt_const Q)
    · exact ((((hL _).mul (hfhl_stage _)).sub ((hV j).mul (hfhv_stage j))).sub
        ((hL _).mul (hfhl_stage j))).add ((hV _).mul (hfhv_stage _))
    · have hfhlCond :
          DifferentiableAt ℝ (fun p : PType ↦ laws.fhl Tcond (p.2.2.2.1 j)) p₀ :=
        DifferentiableAt.comp (g := fun q : ℝ × (Fin C → ℝ) ↦ laws.fhl q.1 q.2) p₀
          (differentiableAt_fhl_of_mem hc1 (hmemCond j hj0 hjS))
          ((differentiableAt_const Tcond).prodMk (hyVec j))
      exact (((((differentiableAt_const (1 - eps)).mul (hV j)).mul hfhlCond).sub
        ((hV j).mul (hfhv_stage j))).sub ((hL _).mul (hfhl_stage j))).add
        ((hV _).mul (hfhv_stage _))
    · have hfhlCond :
          DifferentiableAt ℝ (fun p : PType ↦ laws.fhl Tcond (p.2.2.2.1 j)) p₀ :=
        DifferentiableAt.comp (g := fun q : ℝ × (Fin C → ℝ) ↦ laws.fhl q.1 q.2) p₀
          (differentiableAt_fhl_of_mem hc1 (hmemCond j hj0 hjS))
          ((differentiableAt_const Tcond).prodMk (hyVec j))
      exact (((((differentiableAt_const (1 - eps)).mul (hV j)).mul hfhlCond).sub
        ((hV j).mul (hfhv_stage j))).sub (differentiableAt_const 0)).add
        ((hV _).mul (hfhv_stage _))
  simp_rw [aebalVal_def]
  have haTerm : DifferentiableAt ℝ
      (fun p : PType ↦
        ∑ i : Fin C, aVec laws P (p.2.2.2.2 j) (p.2.2.1 j) i *
          compNumVal eps p.1 p.2.1 p.2.2.1 p.2.2.2.1 0 j i) p₀ :=
    DifferentiableAt.fun_sum fun i _ ↦ (differentiableAt_pi.mp haVec i).mul (hcomp i)
  have hbTerm : DifferentiableAt ℝ
      (fun p : PType ↦ n j * bScalar laws P (p.2.2.2.2 j) (p.2.2.1 j) * Pdot) p₀ :=
    ((differentiableAt_const (n j)).mul hb).mul (differentiableAt_const Pdot)
  exact (((htot.mul (hfhl_stage j)).add haTerm).add hbTerm).sub henth

/-- Coordinate-space differentiability of `aebalVal` on `η : ι → ℝ`. -/
lemma differentiableAt_aebalVal_assembled {S : ℕ} {ι : Type*} [Finite ι]
    {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))}
    {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) (eps P Q Tcond Pdot : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (liquidIdx : Fin (S - 1) → ι) (vaporIdx : Fin S → ι)
    (yMoleIdx : Fin S → Fin C → ι) (tempIdx : Fin S → ι) (xLastIdx : Fin S → ι)
    (η : ι → ℝ) (j : Fin S)
    (hmemVle : (P, η (tempIdx j), assembledX xHat (fun m ↦ η (xLastIdx m)) j) ∈ Ufvle)
    (hmemHl : ∀ k : Fin S,
      (η (tempIdx k), assembledX xHat (fun m ↦ η (xLastIdx m)) k) ∈ Ufhl)
    (hmemHv : ∀ k : Fin S, (η (tempIdx k), fun i ↦ η (yMoleIdx k i)) ∈ Ufhv)
    (hmemCond : ∀ k : Fin S, k.val ≠ 0 → ¬ k.val + 1 < S →
      (Tcond, fun i ↦ η (yMoleIdx k i)) ∈ Ufhl)
    (hTvle : (∑ i : Fin C, partialTvle laws i P (η (tempIdx j))
      (assembledX xHat (fun m ↦ η (xLastIdx m)) j)) ≠ 0) :
    DifferentiableAt ℝ
      (fun η' : ι → ℝ ↦
        aebalVal laws eps P Q Tcond Pdot n (fun m ↦ η' (liquidIdx m))
          (fun m ↦ η' (vaporIdx m)) (assembledX xHat (fun m ↦ η' (xLastIdx m)))
          (fun m c ↦ η' (yMoleIdx m c)) (fun m ↦ η' (tempIdx m)) j)
      η := by
  cases nonempty_fintype ι
  have hBase := differentiableAt_aebalVal_of_mem hc2 eps P Q Tcond Pdot n
    (L := fun m ↦ η (liquidIdx m)) (V := fun m ↦ η (vaporIdx m))
    (x := assembledX xHat (fun m ↦ η (xLastIdx m))) (y := fun m c ↦ η (yMoleIdx m c))
    (T := fun m ↦ η (tempIdx m)) j hmemVle hmemHl hmemHv hmemCond hTvle
  have hL : DifferentiableAt ℝ (fun η' : ι → ℝ ↦ fun m ↦ η' (liquidIdx m)) η :=
    differentiableAt_pi.mpr fun m ↦ differentiableAt_proj (liquidIdx m) η
  have hV : DifferentiableAt ℝ (fun η' : ι → ℝ ↦ fun m ↦ η' (vaporIdx m)) η :=
    differentiableAt_pi.mpr fun m ↦ differentiableAt_proj (vaporIdx m) η
  have hX : DifferentiableAt ℝ
      (fun η' : ι → ℝ ↦ assembledX xHat (fun m ↦ η' (xLastIdx m))) η := by
    refine differentiableAt_pi.mpr fun m ↦ differentiableAt_pi.mpr fun c ↦ ?_
    simp only [assembledX_apply]
    split_ifs
    · exact differentiableAt_const _
    · exact differentiableAt_proj (xLastIdx m) η
  have hY : DifferentiableAt ℝ (fun η' : ι → ℝ ↦ fun m c ↦ η' (yMoleIdx m c)) η :=
    differentiableAt_pi.mpr fun m ↦ differentiableAt_pi.mpr fun c ↦
      differentiableAt_proj (yMoleIdx m c) η
  have hT : DifferentiableAt ℝ (fun η' : ι → ℝ ↦ fun m ↦ η' (tempIdx m)) η :=
    differentiableAt_pi.mpr fun m ↦ differentiableAt_proj (tempIdx m) η
  exact hBase.comp η (hL.prodMk (hV.prodMk (hX.prodMk (hY.prodMk hT))))

end SubmodelC2Calculus

/-! ### 2. Stage Vapor-Perturbation Identities for `aebalVal` -/

section AebalVaporHelpers

lemma revFin_val {S : ℕ} (r : Fin S) : (revFin r).val = S - 1 - r.val := rfl

lemma revFin_head {S : ℕ} (hS : 1 ≤ S) :
    revFin ⟨0, hS⟩ = ⟨S - 1, Nat.sub_lt hS Nat.zero_lt_one⟩ := by
  apply Fin.ext
  rw [revFin_val]
  dsimp only [Fin.val_mk]
  omega

lemma totMoleVal_update_gt {S : ℕ} (eps : ℝ) (L : Fin (S - 1) → ℝ)
    (V : Fin S → ℝ) {k m : Fin S} (hkm : k < m) (s : ℝ) :
    totMoleVal eps L (V + s • Pi.single m (1 : ℝ)) k = totMoleVal eps L V k := by
  have hkval : k.val < m.val := hkm
  have hkS : k.val + 1 < S := lt_of_le_of_lt hkval m.isLt
  have hne1 : k ≠ m := hkm.ne
  have hne2 : (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin S) ≠ m := by
    intro h; have hv := congr_arg Fin.val h; dsimp only at hv; omega
  rw [totMoleVal_def, totMoleVal_def]
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · simp [hk0, Pi.single_eq_of_ne hne1]
  · simp [Nat.ne_of_gt hkpos, hkS, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]

lemma enthVal_update_gt {S C : ℕ} (laws : ColumnLaws C) (eps Q Tcond : ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (x y : Fin S → Fin C → ℝ) (T : Fin S → ℝ)
    {k m : Fin S} (hkm : k < m) (s : ℝ) :
    enthVal laws eps Q Tcond L (V + s • Pi.single m (1 : ℝ)) x y T k =
      enthVal laws eps Q Tcond L V x y T k := by
  have hkval : k.val < m.val := hkm
  have hkS : k.val + 1 < S := lt_of_le_of_lt hkval m.isLt
  have hne1 : k ≠ m := hkm.ne
  have hne2 : (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin S) ≠ m := by
    intro h; have hv := congr_arg Fin.val h; dsimp only at hv; omega
  rw [enthVal_def, enthVal_def]
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · simp [hk0, Pi.single_eq_of_ne hne1]
  · simp [Nat.ne_of_gt hkpos, hkS, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]

lemma totMoleVal_add_single_vapor {S : ℕ} (hS : 2 ≤ S) (eps : ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (k : Fin S) (s : ℝ) :
    totMoleVal eps L (V + s • Pi.single k (1 : ℝ)) k =
      totMoleVal eps L V k + (if k.val + 1 = S then -eps else -1) * s := by
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
    have h1S : (⟨0, by omega⟩ : Fin S).val + 1 ≠ S := by dsimp only; omega
    rw [hk, totMoleVal_pot hS, totMoleVal_pot hS]
    simp only [h1S, ↓reduceIte, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one]
    ring
  · by_cases hkS : k.val + 1 < S
    · rw [totMoleVal_mid hkpos hkS, totMoleVal_mid hkpos hkS]
      have hprev : (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin S) ≠ k := by
        intro h; have hv := congr_arg Fin.val h; dsimp only at hv; omega
      have hne : k.val + 1 ≠ S := by omega
      simp only [hne, ↓reduceIte, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hprev, smul_eq_mul, mul_one, mul_zero, add_zero]
      ring
    · have hk : k = ⟨S - 1, by omega⟩ := by
        apply Fin.ext; dsimp only [Fin.val_mk]; have := k.isLt; omega
      have hkeq : (⟨S - 1, by omega⟩ : Fin S).val + 1 = S := by dsimp only; omega
      have hprev : (⟨S - 2, by omega⟩ : Fin S) ≠ ⟨S - 1, by omega⟩ := by
        intro h; have hv := congr_arg Fin.val h; dsimp only at hv; omega
      rw [hk, totMoleVal_head hS, totMoleVal_head hS]
      simp only [hkeq, ↓reduceIte, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hprev, smul_eq_mul, mul_one, mul_zero, add_zero]
      ring

lemma enthVal_add_single_vapor {S C : ℕ} (hS : 2 ≤ S) (laws : ColumnLaws C)
    (eps Q Tcond : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (x y : Fin S → Fin C → ℝ)
    (T : Fin S → ℝ) (k : Fin S) (s : ℝ) :
    enthVal laws eps Q Tcond L (V + s • Pi.single k (1 : ℝ)) x y T k =
      enthVal laws eps Q Tcond L V x y T k +
        (if k.val + 1 = S then (1 - eps) * laws.fhl Tcond (y k) - laws.fhv (T k) (y k)
         else -laws.fhv (T k) (y k)) * s := by
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
    have h1S : (⟨0, by omega⟩ : Fin S).val + 1 ≠ S := by dsimp only; omega
    rw [hk, enthVal_pot hS, enthVal_pot hS]
    simp only [h1S, ↓reduceIte, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one]
    ring
  · by_cases hkS : k.val + 1 < S
    · rw [enthVal_mid hkpos hkS, enthVal_mid hkpos hkS]
      have hprev : (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin S) ≠ k := by
        intro h; have hv := congr_arg Fin.val h; dsimp only at hv; omega
      have hne : k.val + 1 ≠ S := by omega
      simp only [hne, ↓reduceIte, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hprev, smul_eq_mul, mul_one, mul_zero, add_zero]
      ring
    · have hk : k = ⟨S - 1, by omega⟩ := by
        apply Fin.ext; dsimp only [Fin.val_mk]; have := k.isLt; omega
      have hkeq : (⟨S - 1, by omega⟩ : Fin S).val + 1 = S := by dsimp only; omega
      have hprev : (⟨S - 2, by omega⟩ : Fin S) ≠ ⟨S - 1, by omega⟩ := by
        intro h; have hv := congr_arg Fin.val h; dsimp only at hv; omega
      rw [hk, enthVal_head hS, enthVal_head hS]
      simp only [hkeq, ↓reduceIte, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hprev, smul_eq_mul, mul_one, mul_zero, add_zero]
      ring

lemma aebalVal_update_gt {S C : ℕ} (hS : 2 ≤ S) (laws : ColumnLaws C)
    (eps P Q Tcond Pdot : ℝ) (n : Fin S → ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ)
    (x y : Fin S → Fin C → ℝ) (T : Fin S → ℝ) {k m : Fin S} (hkm : k < m) (s : ℝ) :
    aebalVal laws eps P Q Tcond Pdot n L (V + s • Pi.single m (1 : ℝ)) x y T k =
      aebalVal laws eps P Q Tcond Pdot n L V x y T k := by
  have hsum :
      (∑ i : Fin C, aVec laws P (T k) (x k) i *
          compNumVal eps L (V + s • Pi.single m (1 : ℝ)) x y 0 k i) =
        ∑ i : Fin C, aVec laws P (T k) (x k) i * compNumVal eps L V x y 0 k i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [compNumVal_update_gt hS eps L V x y 0 hkm i s]
  rw [aebalVal_def, aebalVal_def, totMoleVal_update_gt eps L V hkm s,
    enthVal_update_gt laws eps Q Tcond L V x y T hkm s, hsum]

lemma aebalVal_add_single_vapor {S C : ℕ} (hS : 2 ≤ S) (laws : ColumnLaws C)
    (eps P Q Tcond Pdot : ℝ) (n : Fin S → ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ)
    (x y : Fin S → Fin C → ℝ) (T : Fin S → ℝ) (k : Fin S) (s : ℝ) :
    aebalVal laws eps P Q Tcond Pdot n L (V + s • Pi.single k (1 : ℝ)) x y T k =
      aebalVal laws eps P Q Tcond Pdot n L V x y T k +
        (if k.val + 1 = S then
          -eps * laws.fhl (T k) (x k) -
            eps * (∑ i : Fin C, aVec laws P (T k) (x k) i * (y k i - x k i)) -
            (1 - eps) * laws.fhl Tcond (y k) + laws.fhv (T k) (y k)
         else
          -laws.fhl (T k) (x k) -
            (∑ i : Fin C, aVec laws P (T k) (x k) i * (y k i - x k i)) +
            laws.fhv (T k) (y k)) * s := by
  rw [aebalVal_def, aebalVal_def, totMoleVal_add_single_vapor hS,
    enthVal_add_single_vapor hS]
  have hscale : ∀ c : ℝ,
      (∑ i : Fin C, aVec laws P (T k) (x k) i * ((c * (y k i - x k i)) * s)) =
        (c * ∑ i : Fin C, aVec laws P (T k) (x k) i * (y k i - x k i)) * s := by
    intro c
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsum :
      (∑ i : Fin C, aVec laws P (T k) (x k) i *
          compNumVal eps L (V + s • Pi.single k (1 : ℝ)) x y 0 k i) =
        (∑ i : Fin C, aVec laws P (T k) (x k) i * compNumVal eps L V x y 0 k i) +
          (if k.val + 1 = S then
            -eps * ∑ i : Fin C, aVec laws P (T k) (x k) i * (y k i - x k i)
           else -∑ i : Fin C, aVec laws P (T k) (x k) i * (y k i - x k i)) * s := by
    simp_rw [compNumVal_add_single_vapor hS, Pi.zero_apply, sub_zero, mul_add,
      Finset.sum_add_distrib]
    congr 1
    split_ifs with hk
    · exact hscale (-eps)
    · simpa [neg_one_mul] using hscale (-1)
  rw [hsum]
  split_ifs <;> ring

end AebalVaporHelpers

end Papers.arxiv_2506_21483

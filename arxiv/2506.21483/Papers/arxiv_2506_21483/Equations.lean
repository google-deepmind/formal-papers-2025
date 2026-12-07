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

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2506_21483.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Order.Field

/-!
# Batch Distillation MESH Equations and Calculus API

API lemmas, efflux/reflux duality, Fréchet calculus from `LawsC1On`, and stage-wise balance
evaluations for the MESH and index-reduced DAE systems in `Papers.arxiv_2506_21483.Defs`.

## Main declarations

* `Papers.arxiv_2506_21483.last_eq_one_sub_sum_iff`: last-component elimination on `Fin C`.
* `Papers.arxiv_2506_21483.effluxRate`, `Papers.arxiv_2506_21483.refluxRate`,
  `Papers.arxiv_2506_21483.refluxOfEfflux`, `Papers.arxiv_2506_21483.effluxOfReflux`,
  `Papers.arxiv_2506_21483.tendsto_effluxOfReflux_atTop`: efflux/reflux duality `(303)-(305)`.
* `Papers.arxiv_2506_21483.partialPvle_eq_fderiv`,
  `Papers.arxiv_2506_21483.hasDerivWithinAt_fvle_comp`,
  `Papers.arxiv_2506_21483.hasDerivWithinAt_fhl_comp`: `C¹` partial derivatives and chain rules.
* `Papers.arxiv_2506_21483.totMoleVal_pot`, `Papers.arxiv_2506_21483.compNumVal_pot`,
  `Papers.arxiv_2506_21483.origCompVal_pot`, `Papers.arxiv_2506_21483.enthVal_pot`,
  `Papers.arxiv_2506_21483.totMoleVal_mul_add_compNumVal_zero`: pot, tray, and head evaluations.

## Source correspondence

* `paper.tex` (`arXiv:2506.21483v1`): Section 2.1 (`ass:setting`, eqs. `(303)-(305)`), Section 2.2
  (`ass:submodels`, eqs. `(320)-(355)`), Section 2.3 (`(446)-(517)`), Section 2.4 (`(547)-(549)`),
  Appendix A.2 (`(1231)-(1273)`), and Appendix A.3 (`(1285)-(1291)`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2506_21483

open BigOperators

/-! ### 1. Finite Index Helpers -/

lemma last_eq_one_sub_sum_iff {C : ℕ} (hC : 1 ≤ C) (v : Fin C → ℝ) :
    v ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ =
      1 - ∑ i : Fin (C - 1), v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩ ↔
      (∑ i : Fin C, v i) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, C = m + 1 := ⟨C - 1, (Nat.sub_add_cancel hC).symm⟩
  have hsum : (∑ i : Fin (m + 1), v i) = (∑ i : Fin m, v i.castSucc) + v (Fin.last m) :=
    Fin.sum_univ_castSucc v
  have hcast :
      (∑ i : Fin (m + 1 - 1),
        v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le (m + 1) 1)⟩) =
        ∑ i : Fin m, v i.castSucc := Finset.sum_congr rfl fun i _ ↦ rfl
  have hlast :
      v ⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.zero_lt_one⟩ = v (Fin.last m) := rfl
  rw [hsum, hlast, hcast]
  constructor <;> intro h <;> linarith

/-! ### 2. Thermodynamic Submodel API and Fréchet Calculus -/

section SubmodelCalculus

variable {C : ℕ}

lemma lawsC1On_iff (laws : ColumnLaws C) (Ufvle : Set (ℝ × ℝ × (Fin C → ℝ)))
    (Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))) (Ufhold : Set ℝ) :
    LawsC1On laws Ufvle Ufhl Ufhv Ufhold ↔
      IsOpen Ufvle ∧ IsOpen Ufhl ∧ IsOpen Ufhv ∧ IsOpen Ufhold ∧
      (∀ i, ContDiffOn ℝ 1 (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ laws.fvle i q.1 q.2.1 q.2.2) Ufvle) ∧
      ContDiffOn ℝ 1 (fun q : ℝ × (Fin C → ℝ) ↦ laws.fhl q.1 q.2) Ufhl ∧
      ContDiffOn ℝ 1 (fun q : ℝ × (Fin C → ℝ) ↦ laws.fhv q.1 q.2) Ufhv ∧
      ContDiffOn ℝ 1 laws.fhold Ufhold := by rfl

lemma partialPvle_def (laws : ColumnLaws C) (i : Fin C) (P T : ℝ) (x : Fin C → ℝ) :
    partialPvle laws i P T x = deriv (fun p ↦ laws.fvle i p T x) P := rfl

lemma partialTvle_def (laws : ColumnLaws C) (i : Fin C) (P T : ℝ) (x : Fin C → ℝ) :
    partialTvle laws i P T x = deriv (fun t ↦ laws.fvle i P t x) T := rfl

lemma partialXvle_def (laws : ColumnLaws C) (i : Fin C) (P T : ℝ) (x : Fin C → ℝ) :
    partialXvle laws i P T x =
      fun k ↦ deriv (fun s : ℝ ↦ laws.fvle i P T (x + s • Pi.single k (1 : ℝ))) 0 := rfl

@[simp, grind =] lemma partialXvle_apply (laws : ColumnLaws C) (i : Fin C) (P T : ℝ)
    (x : Fin C → ℝ) (k : Fin C) :
    partialXvle laws i P T x k =
      deriv (fun s : ℝ ↦ laws.fvle i P T (x + s • Pi.single k (1 : ℝ))) 0 := rfl

lemma partialThl_def (laws : ColumnLaws C) (T : ℝ) (x : Fin C → ℝ) :
    partialThl laws T x = deriv (fun t ↦ laws.fhl t x) T := rfl

lemma partialXhl_def (laws : ColumnLaws C) (T : ℝ) (x : Fin C → ℝ) :
    partialXhl laws T x =
      fun k ↦ deriv (fun s : ℝ ↦ laws.fhl T (x + s • Pi.single k (1 : ℝ))) 0 := rfl

@[simp, grind =] lemma partialXhl_apply (laws : ColumnLaws C) (T : ℝ) (x : Fin C → ℝ)
    (k : Fin C) :
    partialXhl laws T x k =
      deriv (fun s : ℝ ↦ laws.fhl T (x + s • Pi.single k (1 : ℝ))) 0 := rfl

lemma derivHold_def (laws : ColumnLaws C) (L : ℝ) :
    derivHold laws L = deriv laws.fhold L := rfl

lemma aVec_def (laws : ColumnLaws C) (P T : ℝ) (x : Fin C → ℝ) :
    aVec laws P T x = fun k ↦ partialXhl laws T x k -
      partialThl laws T x * (∑ i : Fin C, partialXvle laws i P T x k) /
        (∑ i : Fin C, partialTvle laws i P T x) := rfl

@[simp, grind =] lemma aVec_apply (laws : ColumnLaws C) (P T : ℝ) (x : Fin C → ℝ) (k : Fin C) :
    aVec laws P T x k = partialXhl laws T x k -
      partialThl laws T x * (∑ i : Fin C, partialXvle laws i P T x k) /
        (∑ i : Fin C, partialTvle laws i P T x) := rfl

lemma bScalar_def (laws : ColumnLaws C) (P T : ℝ) (x : Fin C → ℝ) :
    bScalar laws P T x = -partialThl laws T x * (∑ i : Fin C, partialPvle laws i P T x) /
      (∑ i : Fin C, partialTvle laws i P T x) := rfl

/-! #### Fréchet Differentiability and Chain Rules from `LawsC1On` -/

lemma differentiableAt_fvle_of_mem {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {P T : ℝ} {x : Fin C → ℝ}
    (hmem : (P, T, x) ∈ Ufvle) (i : Fin C) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ laws.fvle i q.1 q.2.1 q.2.2) (P, T, x) :=
  ((hc1.2.2.2.2.1 i).differentiableOn one_ne_zero).differentiableAt (hc1.1.mem_nhds hmem)

lemma differentiableAt_fhl_of_mem {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {T : ℝ} {x : Fin C → ℝ}
    (hmem : (T, x) ∈ Ufhl) :
    DifferentiableAt ℝ (fun q : ℝ × (Fin C → ℝ) ↦ laws.fhl q.1 q.2) (T, x) :=
  (hc1.2.2.2.2.2.1.differentiableOn one_ne_zero).differentiableAt (hc1.2.1.mem_nhds hmem)

lemma differentiableAt_fhv_of_mem {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {T : ℝ} {y : Fin C → ℝ}
    (hmem : (T, y) ∈ Ufhv) :
    DifferentiableAt ℝ (fun q : ℝ × (Fin C → ℝ) ↦ laws.fhv q.1 q.2) (T, y) :=
  (hc1.2.2.2.2.2.2.1.differentiableOn one_ne_zero).differentiableAt (hc1.2.2.1.mem_nhds hmem)

lemma differentiableAt_fhold_of_mem {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {L : ℝ} (hmem : L ∈ Ufhold) :
    DifferentiableAt ℝ laws.fhold L :=
  (hc1.2.2.2.2.2.2.2.differentiableOn one_ne_zero).differentiableAt (hc1.2.2.2.1.mem_nhds hmem)

private lemma hasDerivAt_shift_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {q₀ v : E} (hg : DifferentiableAt ℝ g q₀) :
    HasDerivAt (fun s : ℝ ↦ g (q₀ + s • v)) (fderiv ℝ g q₀ v) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ q₀ + s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q₀
  have hfg : HasFDerivAt g (fderiv ℝ g q₀) (q₀ + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hg.hasFDerivAt
  exact hfg.comp_hasDerivAt 0 hline

private lemma hasDerivAt_of_shift_zero {f : ℝ → ℝ} {a f' : ℝ}
    (h : HasDerivAt (fun s : ℝ ↦ f (a + s)) f' 0) : HasDerivAt f f' a := by
  have hcomp : HasDerivAt ((fun s : ℝ ↦ f (a + s)) ∘ fun t : ℝ ↦ t - a) ((1 : ℝ) • f') a :=
    h.scomp_of_eq a ((hasDerivAt_id' a).sub_const a) (sub_self a).symm
  have hfun : ((fun s : ℝ ↦ f (a + s)) ∘ fun t : ℝ ↦ t - a) = f := by
    funext t; change f (a + (t - a)) = f t; ring_nf
  rwa [hfun, one_smul] at hcomp

private lemma hasDerivAt_line_of_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {q₀ v : E} (hg : DifferentiableAt ℝ g q₀) {φ : ℝ → ℝ} {a : ℝ}
    (hφ : ∀ s, φ (a + s) = g (q₀ + s • v)) : HasDerivAt φ (fderiv ℝ g q₀ v) a := by
  have hfun : (fun s : ℝ ↦ φ (a + s)) = fun s : ℝ ↦ g (q₀ + s • v) := funext hφ
  exact hasDerivAt_of_shift_zero (hfun ▸ hasDerivAt_shift_eval hg)

lemma partialPvle_eq_fderiv {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {P T : ℝ} {x : Fin C → ℝ}
    (hmem : (P, T, x) ∈ Ufvle) (i : Fin C) :
    partialPvle laws i P T x =
      fderiv ℝ (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ laws.fvle i q.1 q.2.1 q.2.2) (P, T, x)
        (1, 0, 0) := by
  have hd := hasDerivAt_line_of_shift (v := ((1 : ℝ), (0 : ℝ), (0 : Fin C → ℝ)))
    (differentiableAt_fvle_of_mem hc1 hmem i) (φ := fun p ↦ laws.fvle i p T x) (a := P)
    fun s ↦ by simp
  rw [partialPvle_def, hd.deriv]

lemma partialTvle_eq_fderiv {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {P T : ℝ} {x : Fin C → ℝ}
    (hmem : (P, T, x) ∈ Ufvle) (i : Fin C) :
    partialTvle laws i P T x =
      fderiv ℝ (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ laws.fvle i q.1 q.2.1 q.2.2) (P, T, x)
        (0, 1, 0) := by
  have hd := hasDerivAt_line_of_shift (v := ((0 : ℝ), (1 : ℝ), (0 : Fin C → ℝ)))
    (differentiableAt_fvle_of_mem hc1 hmem i) (φ := fun t ↦ laws.fvle i P t x) (a := T)
    fun s ↦ by simp
  rw [partialTvle_def, hd.deriv]

lemma partialXvle_eq_fderiv {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {P T : ℝ} {x : Fin C → ℝ}
    (hmem : (P, T, x) ∈ Ufvle) (i k : Fin C) :
    partialXvle laws i P T x k =
      fderiv ℝ (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ laws.fvle i q.1 q.2.1 q.2.2) (P, T, x)
        (0, 0, Pi.single k 1) := by
  have hd := hasDerivAt_shift_eval (v := ((0 : ℝ), (0 : ℝ), Pi.single k (1 : ℝ)))
    (differentiableAt_fvle_of_mem hc1 hmem i)
  have hd' : HasDerivAt (fun s : ℝ ↦ laws.fvle i P T (x + s • Pi.single k (1 : ℝ)))
      (fderiv ℝ (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ laws.fvle i q.1 q.2.1 q.2.2) (P, T, x)
        (0, 0, Pi.single k 1)) 0 := by simpa using hd
  rw [partialXvle_apply, hd'.deriv]

lemma partialThl_eq_fderiv {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {T : ℝ} {x : Fin C → ℝ}
    (hmem : (T, x) ∈ Ufhl) :
    partialThl laws T x =
      fderiv ℝ (fun q : ℝ × (Fin C → ℝ) ↦ laws.fhl q.1 q.2) (T, x) (1, 0) := by
  have hd := hasDerivAt_line_of_shift (v := ((1 : ℝ), (0 : Fin C → ℝ)))
    (differentiableAt_fhl_of_mem hc1 hmem) (φ := fun t ↦ laws.fhl t x) (a := T)
    fun s ↦ by simp
  rw [partialThl_def, hd.deriv]

lemma partialXhl_eq_fderiv {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {T : ℝ} {x : Fin C → ℝ}
    (hmem : (T, x) ∈ Ufhl) (k : Fin C) :
    partialXhl laws T x k =
      fderiv ℝ (fun q : ℝ × (Fin C → ℝ) ↦ laws.fhl q.1 q.2) (T, x) (0, Pi.single k 1) := by
  have hd := hasDerivAt_shift_eval (v := ((0 : ℝ), Pi.single k (1 : ℝ)))
    (differentiableAt_fhl_of_mem hc1 hmem)
  have hd' : HasDerivAt (fun s : ℝ ↦ laws.fhl T (x + s • Pi.single k (1 : ℝ)))
      (fderiv ℝ (fun q : ℝ × (Fin C → ℝ) ↦ laws.fhl q.1 q.2) (T, x) (0, Pi.single k 1)) 0 := by
    simpa using hd
  rw [partialXhl_apply, hd'.deriv]

lemma hasDerivAt_fvle_shiftT {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {P T : ℝ} {x : Fin C → ℝ}
    (hmem : (P, T, x) ∈ Ufvle) (i : Fin C) :
    HasDerivAt (fun t : ℝ ↦ laws.fvle i P t x) (partialTvle laws i P T x) T := by
  have hd := hasDerivAt_line_of_shift (v := ((0 : ℝ), (1 : ℝ), (0 : Fin C → ℝ)))
    (differentiableAt_fvle_of_mem hc1 hmem i) (φ := fun t ↦ laws.fvle i P t x) (a := T)
    fun s ↦ by simp
  rwa [← partialTvle_eq_fderiv hc1 hmem i] at hd

lemma hasDerivAt_fhl_shiftT {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {T : ℝ} {x : Fin C → ℝ}
    (hmem : (T, x) ∈ Ufhl) :
    HasDerivAt (fun t : ℝ ↦ laws.fhl t x) (partialThl laws T x) T := by
  have hd := hasDerivAt_line_of_shift (v := ((1 : ℝ), (0 : Fin C → ℝ)))
    (differentiableAt_fhl_of_mem hc1 hmem) (φ := fun t ↦ laws.fhl t x) (a := T)
    fun s ↦ by simp
  rwa [← partialThl_eq_fderiv hc1 hmem] at hd

lemma hasDerivAt_fhold_shift {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {L : ℝ} (hmem : L ∈ Ufhold) :
    HasDerivAt laws.fhold (derivHold laws L) L := by
  rw [derivHold_def]
  exact (differentiableAt_fhold_of_mem hc1 hmem).hasDerivAt

private lemma fderiv_prod3_decompose (L : ℝ × ℝ × (Fin C → ℝ) →L[ℝ] ℝ)
    (dp dt : ℝ) (dx : Fin C → ℝ) :
    L (dp, dt, dx) = dp * L (1, 0, 0) + dt * L (0, 1, 0) +
      ∑ k : Fin C, dx k * L (0, 0, Pi.single k 1) := by
  have hx : dx = ∑ k : Fin C, dx k • Pi.single k (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hvec : (dp, dt, dx) =
      dp • ((1 : ℝ), (0 : ℝ), (0 : Fin C → ℝ)) + dt • ((0 : ℝ), (1 : ℝ), (0 : Fin C → ℝ)) +
        ∑ k : Fin C, dx k • ((0 : ℝ), (0 : ℝ), Pi.single k (1 : ℝ)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · apply Prod.ext
      · simp [Prod.snd_sum, Prod.fst_sum]
      · simpa [Prod.snd_sum] using hx
  rw [hvec, map_add, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]

private lemma fderiv_prod2_decompose (L : ℝ × (Fin C → ℝ) →L[ℝ] ℝ)
    (dt : ℝ) (dx : Fin C → ℝ) :
    L (dt, dx) = dt * L (1, 0) + ∑ k : Fin C, dx k * L (0, Pi.single k 1) := by
  have hx : dx = ∑ k : Fin C, dx k • Pi.single k (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hvec : (dt, dx) = dt • ((1 : ℝ), (0 : Fin C → ℝ)) +
      ∑ k : Fin C, dx k • ((0 : ℝ), Pi.single k (1 : ℝ)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simpa [Prod.snd_sum] using hx
  rw [hvec, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]

lemma hasDerivWithinAt_fvle_comp {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold)
    {P T : ℝ → ℝ} {x : Fin C → ℝ → ℝ} {I : Set ℝ} {t P' T' : ℝ} {x' : Fin C → ℝ}
    (hmem : (P t, T t, fun k ↦ x k t) ∈ Ufvle)
    (hP : HasDerivWithinAt P P' I t) (hT : HasDerivWithinAt T T' I t)
    (hx : ∀ k, HasDerivWithinAt (x k) (x' k) I t) (i : Fin C) :
    HasDerivWithinAt (fun ξ ↦ laws.fvle i (P ξ) (T ξ) (fun k ↦ x k ξ))
      (partialPvle laws i (P t) (T t) (fun k ↦ x k t) * P' +
        partialTvle laws i (P t) (T t) (fun k ↦ x k t) * T' +
        ∑ k : Fin C, partialXvle laws i (P t) (T t) (fun m ↦ x m t) k * x' k) I t := by
  have hpath : HasDerivWithinAt (fun ξ ↦ (P ξ, T ξ, fun k ↦ x k ξ)) (P', T', x') I t :=
    hP.prodMk (hT.prodMk (hasDerivWithinAt_pi.mpr fun k ↦ hx k))
  have hf := (differentiableAt_fvle_of_mem hc1 hmem i).hasFDerivAt.comp_hasDerivWithinAt t hpath
  have hdec := fderiv_prod3_decompose
    (fderiv ℝ (fun q : ℝ × ℝ × (Fin C → ℝ) ↦ laws.fvle i q.1 q.2.1 q.2.2)
      (P t, T t, fun k ↦ x k t)) P' T' x'
  rw [← partialPvle_eq_fderiv hc1 hmem i, ← partialTvle_eq_fderiv hc1 hmem i] at hdec
  simp_rw [← partialXvle_eq_fderiv hc1 hmem i] at hdec
  have hval : P' * partialPvle laws i (P t) (T t) (fun k ↦ x k t) +
      T' * partialTvle laws i (P t) (T t) (fun k ↦ x k t) +
      ∑ k : Fin C, x' k * partialXvle laws i (P t) (T t) (fun m ↦ x m t) k =
      partialPvle laws i (P t) (T t) (fun k ↦ x k t) * P' +
        partialTvle laws i (P t) (T t) (fun k ↦ x k t) * T' +
        ∑ k : Fin C, partialXvle laws i (P t) (T t) (fun m ↦ x m t) k * x' k := by
    simp only [mul_comm]
  rwa [hdec, hval] at hf

lemma hasDerivWithinAt_fhl_comp {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold)
    {T : ℝ → ℝ} {x : Fin C → ℝ → ℝ} {I : Set ℝ} {t T' : ℝ} {x' : Fin C → ℝ}
    (hmem : (T t, fun k ↦ x k t) ∈ Ufhl)
    (hT : HasDerivWithinAt T T' I t) (hx : ∀ k, HasDerivWithinAt (x k) (x' k) I t) :
    HasDerivWithinAt (fun ξ ↦ laws.fhl (T ξ) (fun k ↦ x k ξ))
      (partialThl laws (T t) (fun k ↦ x k t) * T' +
        ∑ k : Fin C, partialXhl laws (T t) (fun m ↦ x m t) k * x' k) I t := by
  have hpath : HasDerivWithinAt (fun ξ ↦ (T ξ, fun k ↦ x k ξ)) (T', x') I t :=
    hT.prodMk (hasDerivWithinAt_pi.mpr fun k ↦ hx k)
  have hf := (differentiableAt_fhl_of_mem hc1 hmem).hasFDerivAt.comp_hasDerivWithinAt t hpath
  have hdec := fderiv_prod2_decompose
    (fderiv ℝ (fun q : ℝ × (Fin C → ℝ) ↦ laws.fhl q.1 q.2) (T t, fun k ↦ x k t)) T' x'
  rw [← partialThl_eq_fderiv hc1 hmem] at hdec
  simp_rw [← partialXhl_eq_fderiv hc1 hmem] at hdec
  have hval : T' * partialThl laws (T t) (fun k ↦ x k t) +
      ∑ k : Fin C, x' k * partialXhl laws (T t) (fun m ↦ x m t) k =
      partialThl laws (T t) (fun k ↦ x k t) * T' +
        ∑ k : Fin C, partialXhl laws (T t) (fun m ↦ x m t) k * x' k := by
    simp only [mul_comm]
  rwa [hdec, hval] at hf

end SubmodelCalculus

/-! ### 3. Trajectory API and Efflux/Reflux Duality -/

/-- Efflux flowrate `E = ε V^S` (`sec:setting`). -/
def effluxRate (ctrl : ColumnControls) (Vhead t : ℝ) : ℝ := ctrl.eps t * Vhead

lemma effluxRate_def (ctrl : ColumnControls) (Vhead t : ℝ) :
    effluxRate ctrl Vhead t = ctrl.eps t * Vhead := by
  unfold effluxRate; exact Eq.refl (ctrl.eps t * Vhead)

/-- Reflux flowrate `F = L^S = (1 - ε) V^S` (`sec:setting`). -/
def refluxRate (ctrl : ColumnControls) (Vhead t : ℝ) : ℝ := (1 - ctrl.eps t) * Vhead

lemma refluxRate_def (ctrl : ColumnControls) (Vhead t : ℝ) :
    refluxRate ctrl Vhead t = (1 - ctrl.eps t) * Vhead := by
  unfold refluxRate; exact Eq.refl ((1 - ctrl.eps t) * Vhead)

/-- Reflux ratio `R = (1 - ε) / ε` as a function of efflux ratio `ε` (`eq:efflux-and-reflux-ratio`).
Defined only for `ε ≠ 0`; `ε = 0` corresponds to infinite reflux. -/
noncomputable def refluxOfEfflux (e : ℝ) : ℝ := (1 - e) / e

lemma refluxOfEfflux_def (e : ℝ) : refluxOfEfflux e = (1 - e) / e := by
  unfold refluxOfEfflux; rfl

/-- Efflux ratio `ε = 1 / (1 + R)` as a function of reflux ratio `R`
(`eq:efflux-and-reflux-ratio`). -/
noncomputable def effluxOfReflux (r : ℝ) : ℝ := 1 / (1 + r)

lemma effluxOfReflux_def (r : ℝ) : effluxOfReflux r = 1 / (1 + r) := by
  unfold effluxOfReflux; rfl

lemma effluxOfReflux_refluxOfEfflux {e : ℝ} (he : e ≠ 0) :
    effluxOfReflux (refluxOfEfflux e) = e := by
  rw [effluxOfReflux_def, refluxOfEfflux_def]; field_simp; ring

lemma refluxOfEfflux_effluxOfReflux {r : ℝ} (hr : 1 + r ≠ 0) :
    refluxOfEfflux (effluxOfReflux r) = r := by
  rw [refluxOfEfflux_def, effluxOfReflux_def]; field_simp; ring

lemma effluxOfReflux_mem_Ioc {r : ℝ} (hr : 0 ≤ r) : effluxOfReflux r ∈ Set.Ioc 0 1 := by
  rw [effluxOfReflux_def, Set.mem_Ioc]
  have h1r : 0 < 1 + r := by linarith
  exact ⟨div_pos one_pos h1r, (div_le_one h1r).mpr (by linarith)⟩

lemma refluxOfEfflux_nonneg {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) : 0 ≤ refluxOfEfflux e := by
  rw [refluxOfEfflux_def]
  exact div_nonneg (sub_nonneg.mpr he1) he0.le

/-- Infinite-reflux limit `ε = 1 / (1 + R) → 0` as `R → ∞` (`(303)-(305)`). -/
lemma tendsto_effluxOfReflux_atTop :
    Filter.Tendsto effluxOfReflux Filter.atTop (nhds 0) := by
  have hEq : effluxOfReflux = fun r : ℝ ↦ (1 + r)⁻¹ := by
    funext r; rw [effluxOfReflux_def, one_div]
  have hShift : Filter.Tendsto (fun r : ℝ ↦ 1 + r) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b - 1, fun r hr ↦ by linarith⟩
  rw [hEq]
  exact (tendsto_inv_atTop_zero : Filter.Tendsto (fun r : ℝ ↦ r⁻¹) Filter.atTop (nhds 0)).comp
    hShift

lemma ColumnTrajectory.xVec_def {S C : ℕ} (traj : ColumnTrajectory S C) (j : Fin S) (t : ℝ) :
    traj.xVec j t = fun i ↦ traj.x j i t := rfl

@[simp, grind =] lemma ColumnTrajectory.xVec_apply {S C : ℕ} (traj : ColumnTrajectory S C)
    (j : Fin S) (t : ℝ) (i : Fin C) : traj.xVec j t i = traj.x j i t := rfl

lemma ColumnTrajectory.yVec_def {S C : ℕ} (traj : ColumnTrajectory S C) (j : Fin S) (t : ℝ) :
    traj.yVec j t = fun i ↦ traj.y j i t := rfl

@[simp, grind =] lemma ColumnTrajectory.yVec_apply {S C : ℕ} (traj : ColumnTrajectory S C)
    (j : Fin S) (t : ℝ) (i : Fin C) : traj.yVec j t i = traj.y j i t := rfl

lemma apparatusHoldup_def {S C : ℕ} (traj : ColumnTrajectory S C) (t : ℝ) :
    apparatusHoldup traj t = ∑ j : Fin S, traj.n j t := rfl

lemma apparatusComp_def {S C : ℕ} (traj : ColumnTrajectory S C) (t : ℝ) :
    apparatusComp traj t =
      fun i ↦ (∑ j : Fin S, traj.n j t * traj.x j i t) / apparatusHoldup traj t := rfl

@[simp, grind =] lemma apparatusComp_apply {S C : ℕ} (traj : ColumnTrajectory S C) (t : ℝ)
    (i : Fin C) :
    apparatusComp traj t i = (∑ j : Fin S, traj.n j t * traj.x j i t) / apparatusHoldup traj t :=
  rfl

/-! ### 4. Stage-Wise Balance Evaluators and DAE Solution Predicates -/

section StageResiduals

variable {S C : ℕ}

lemma totMoleVal_def (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (j : Fin S) :
    totMoleVal eps L V j =
      if j.val = 0 then (if h0 : 0 < S - 1 then L ⟨0, h0⟩ else 0) - V j
      else if hjs : j.val + 1 < S then L ⟨j.val, Nat.lt_sub_of_add_lt hjs⟩ - V j -
        L ⟨j.val - 1, by have := j.isLt; omega⟩ + V ⟨j.val - 1, by have := j.isLt; omega⟩
      else -eps * V j - (if hprev : j.val - 1 < S - 1 then L ⟨j.val - 1, hprev⟩ else 0) +
        V ⟨j.val - 1, by have := j.isLt; omega⟩ := rfl

lemma totMoleVal_pot (hS : 2 ≤ S) (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) :
    totMoleVal eps L V ⟨0, by omega⟩ = L ⟨0, by omega⟩ - V ⟨0, by omega⟩ := by
  rw [totMoleVal_def]; dsimp only; split_ifs <;> first | rfl | omega

lemma totMoleVal_mid {j : Fin S} (hj0 : 0 < j.val) (hjS : j.val + 1 < S)
    (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) :
    totMoleVal eps L V j = L ⟨j.val, Nat.lt_sub_of_add_lt hjS⟩ - V j -
      L ⟨j.val - 1, by have := j.isLt; omega⟩ + V ⟨j.val - 1, by have := j.isLt; omega⟩ := by
  rw [totMoleVal_def]; split_ifs <;> first | rfl | omega

lemma totMoleVal_head (hS : 2 ≤ S) (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) :
    totMoleVal eps L V ⟨S - 1, by omega⟩ =
      -eps * V ⟨S - 1, by omega⟩ - L ⟨S - 2, by omega⟩ + V ⟨S - 2, by omega⟩ := by
  rw [totMoleVal_def]; dsimp only; split_ifs <;> try omega
  have hsub : S - 1 - 1 = S - 2 := by omega
  simp_rw [hsub]

lemma compNumVal_def (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ)
    (x y δ : Fin S → Fin C → ℝ) (j : Fin S) (i : Fin C) :
    compNumVal eps L V x y δ j i =
      if j.val = 0 then (if h1 : 1 < S then L ⟨0, by omega⟩ * (x ⟨1, h1⟩ i - x j i - δ j i) else 0)
        - V j * (y j i - x j i - δ j i)
      else if hjs : j.val + 1 < S then L ⟨j.val, Nat.lt_sub_of_add_lt hjs⟩ *
          (x ⟨j.val + 1, hjs⟩ i - x j i - δ j i) - V j * (y j i - x j i - δ j i) +
          V ⟨j.val - 1, by have := j.isLt; omega⟩ *
            (y ⟨j.val - 1, by have := j.isLt; omega⟩ i - x j i - δ j i)
      else eps * V j * (x j i + δ j i - y j i) + V ⟨j.val - 1, by have := j.isLt; omega⟩ *
        (y ⟨j.val - 1, by have := j.isLt; omega⟩ i - x j i - δ j i) := rfl

lemma compNumVal_pot (hS : 2 ≤ S) (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ)
    (x y δ : Fin S → Fin C → ℝ) (i : Fin C) :
    compNumVal eps L V x y δ ⟨0, by omega⟩ i =
      L ⟨0, by omega⟩ * (x ⟨1, by omega⟩ i - x ⟨0, by omega⟩ i - δ ⟨0, by omega⟩ i) -
        V ⟨0, by omega⟩ * (y ⟨0, by omega⟩ i - x ⟨0, by omega⟩ i - δ ⟨0, by omega⟩ i) := by
  rw [compNumVal_def]; dsimp only; split_ifs <;> first | rfl | omega

lemma compNumVal_mid {j : Fin S} (hj0 : 0 < j.val) (hjS : j.val + 1 < S)
    (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (x y δ : Fin S → Fin C → ℝ) (i : Fin C) :
    compNumVal eps L V x y δ j i =
      L ⟨j.val, Nat.lt_sub_of_add_lt hjS⟩ * (x ⟨j.val + 1, hjS⟩ i - x j i - δ j i) -
        V j * (y j i - x j i - δ j i) + V ⟨j.val - 1, by have := j.isLt; omega⟩ *
          (y ⟨j.val - 1, by have := j.isLt; omega⟩ i - x j i - δ j i) := by
  rw [compNumVal_def]; split_ifs <;> first | rfl | omega

lemma compNumVal_head (hS : 2 ≤ S) (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ)
    (x y δ : Fin S → Fin C → ℝ) (i : Fin C) :
    compNumVal eps L V x y δ ⟨S - 1, by omega⟩ i =
      eps * V ⟨S - 1, by omega⟩ *
        (x ⟨S - 1, by omega⟩ i + δ ⟨S - 1, by omega⟩ i - y ⟨S - 1, by omega⟩ i) +
        V ⟨S - 2, by omega⟩ *
          (y ⟨S - 2, by omega⟩ i - x ⟨S - 1, by omega⟩ i - δ ⟨S - 1, by omega⟩ i) := by
  rw [compNumVal_def]; dsimp only; split_ifs <;> try omega
  have hsub : S - 1 - 1 = S - 2 := by omega
  simp_rw [hsub]

lemma origCompVal_def (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ)
    (x y : Fin S → Fin C → ℝ) (j : Fin S) (i : Fin C) :
    origCompVal eps L V x y j i =
      if j.val = 0 then (if h1 : 1 < S then L ⟨0, by omega⟩ * x ⟨1, h1⟩ i else 0) - V j * y j i
      else if hjs : j.val + 1 < S then L ⟨j.val, Nat.lt_sub_of_add_lt hjs⟩ * x ⟨j.val + 1, hjs⟩ i -
        V j * y j i - L ⟨j.val - 1, by have := j.isLt; omega⟩ * x j i +
        V ⟨j.val - 1, by have := j.isLt; omega⟩ * y ⟨j.val - 1, by have := j.isLt; omega⟩ i
      else -eps * V j * y j i -
        (if hprev : j.val - 1 < S - 1 then L ⟨j.val - 1, hprev⟩ * x j i else 0) +
        V ⟨j.val - 1, by have := j.isLt; omega⟩ * y ⟨j.val - 1, by have := j.isLt; omega⟩ i := rfl

lemma origCompVal_pot (hS : 2 ≤ S) (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ)
    (x y : Fin S → Fin C → ℝ) (i : Fin C) :
    origCompVal eps L V x y ⟨0, by omega⟩ i =
      L ⟨0, by omega⟩ * x ⟨1, by omega⟩ i - V ⟨0, by omega⟩ * y ⟨0, by omega⟩ i := by
  rw [origCompVal_def]; dsimp only; split_ifs <;> first | rfl | omega

lemma origCompVal_mid {j : Fin S} (hj0 : 0 < j.val) (hjS : j.val + 1 < S)
    (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (x y : Fin S → Fin C → ℝ) (i : Fin C) :
    origCompVal eps L V x y j i =
      L ⟨j.val, Nat.lt_sub_of_add_lt hjS⟩ * x ⟨j.val + 1, hjS⟩ i - V j * y j i -
        L ⟨j.val - 1, by have := j.isLt; omega⟩ * x j i +
        V ⟨j.val - 1, by have := j.isLt; omega⟩ * y ⟨j.val - 1, by have := j.isLt; omega⟩ i := by
  rw [origCompVal_def]; split_ifs <;> first | rfl | omega

lemma origCompVal_head (hS : 2 ≤ S) (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ)
    (x y : Fin S → Fin C → ℝ) (i : Fin C) :
    origCompVal eps L V x y ⟨S - 1, by omega⟩ i =
      -eps * V ⟨S - 1, by omega⟩ * y ⟨S - 1, by omega⟩ i -
        L ⟨S - 2, by omega⟩ * x ⟨S - 1, by omega⟩ i +
        V ⟨S - 2, by omega⟩ * y ⟨S - 2, by omega⟩ i := by
  rw [origCompVal_def]; dsimp only; split_ifs <;> try omega
  have hsub : S - 1 - 1 = S - 2 := by omega
  simp_rw [hsub]

lemma totMoleVal_mul_add_compNumVal_zero (hS : 2 ≤ S) (eps : ℝ) (L : Fin (S - 1) → ℝ)
    (V : Fin S → ℝ) (x y : Fin S → Fin C → ℝ) (j : Fin S) (i : Fin C) :
    totMoleVal eps L V j * x j i + compNumVal eps L V x y 0 j i =
      origCompVal eps L V x y j i := by
  rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
  · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj, totMoleVal_pot hS, compNumVal_pot hS,
      origCompVal_pot hS]; simp only [Pi.zero_apply]; ring
  · by_cases hjS : j.val + 1 < S
    · rw [totMoleVal_mid hjpos hjS, compNumVal_mid hjpos hjS, origCompVal_mid hjpos hjS]
      simp only [Pi.zero_apply]; ring
    · have hj : j = ⟨S - 1, by omega⟩ := Fin.ext (by have hlt := j.isLt; dsimp only; omega)
      rw [hj, totMoleVal_head hS, compNumVal_head hS, origCompVal_head hS]
      simp only [Pi.zero_apply]; ring

lemma sum_compNumVal_pot (hS : 2 ≤ S) (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ)
    (x y δ : Fin S → Fin C → ℝ) (hx0 : (∑ i : Fin C, x ⟨0, by omega⟩ i) = 1)
    (hx1 : (∑ i : Fin C, x ⟨1, by omega⟩ i) = 1) :
    (∑ i : Fin C, compNumVal eps L V x y δ ⟨0, by omega⟩ i) =
      -L ⟨0, by omega⟩ * (∑ i : Fin C, δ ⟨0, by omega⟩ i) -
        V ⟨0, by omega⟩ * ((∑ i : Fin C, y ⟨0, by omega⟩ i) - 1 -
          ∑ i : Fin C, δ ⟨0, by omega⟩ i) := by
  simp_rw [compNumVal_pot hS, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hx1, hx0]; ring

lemma sum_compNumVal_mid {j : Fin S} (hj0 : 0 < j.val) (hjS : j.val + 1 < S)
    (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (x y δ : Fin S → Fin C → ℝ)
    (hxj : (∑ i : Fin C, x j i) = 1) (hx1 : (∑ i : Fin C, x ⟨j.val + 1, hjS⟩ i) = 1) :
    (∑ i : Fin C, compNumVal eps L V x y δ j i) =
      -L ⟨j.val, Nat.lt_sub_of_add_lt hjS⟩ * (∑ i : Fin C, δ j i) -
        V j * ((∑ i : Fin C, y j i) - 1 - ∑ i : Fin C, δ j i) +
        V ⟨j.val - 1, by have := j.isLt; omega⟩ *
          ((∑ i : Fin C, y ⟨j.val - 1, by have := j.isLt; omega⟩ i) - 1 -
            ∑ i : Fin C, δ j i) := by
  simp_rw [compNumVal_mid hj0 hjS, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, hxj, hx1]; ring

lemma sum_compNumVal_head (hS : 2 ≤ S) (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ)
    (x y δ : Fin S → Fin C → ℝ) (hxS : (∑ i : Fin C, x ⟨S - 1, by omega⟩ i) = 1) :
    (∑ i : Fin C, compNumVal eps L V x y δ ⟨S - 1, by omega⟩ i) =
      -eps * V ⟨S - 1, by omega⟩ *
          ((∑ i : Fin C, y ⟨S - 1, by omega⟩ i) - 1 - ∑ i : Fin C, δ ⟨S - 1, by omega⟩ i) +
        V ⟨S - 2, by omega⟩ *
          ((∑ i : Fin C, y ⟨S - 2, by omega⟩ i) - 1 - ∑ i : Fin C, δ ⟨S - 1, by omega⟩ i) := by
  simp_rw [compNumVal_head hS, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, hxS]; ring

lemma enthVal_def (laws : ColumnLaws C) (eps Q Tcond : ℝ) (L : Fin (S - 1) → ℝ)
    (V : Fin S → ℝ) (x y : Fin S → Fin C → ℝ) (T : Fin S → ℝ) (j : Fin S) :
    enthVal laws eps Q Tcond L V x y T j =
      if j.val = 0 then (if h1 : 1 < S then L ⟨0, by omega⟩ * laws.fhl (T ⟨1, h1⟩) (x ⟨1, h1⟩)
        else 0) - V j * laws.fhv (T j) (y j) + Q
      else if hjs : j.val + 1 < S then L ⟨j.val, Nat.lt_sub_of_add_lt hjs⟩ *
          laws.fhl (T ⟨j.val + 1, hjs⟩) (x ⟨j.val + 1, hjs⟩) - V j * laws.fhv (T j) (y j) -
          L ⟨j.val - 1, by have := j.isLt; omega⟩ * laws.fhl (T j) (x j) +
          V ⟨j.val - 1, by have := j.isLt; omega⟩ *
            laws.fhv (T ⟨j.val - 1, by have := j.isLt; omega⟩)
              (y ⟨j.val - 1, by have := j.isLt; omega⟩)
      else (1 - eps) * V j * laws.fhl Tcond (y j) - V j * laws.fhv (T j) (y j) -
        (if hprev : j.val - 1 < S - 1 then L ⟨j.val - 1, hprev⟩ * laws.fhl (T j) (x j) else 0) +
        V ⟨j.val - 1, by have := j.isLt; omega⟩ *
          laws.fhv (T ⟨j.val - 1, by have := j.isLt; omega⟩)
            (y ⟨j.val - 1, by have := j.isLt; omega⟩) := rfl

lemma enthVal_pot (hS : 2 ≤ S) (laws : ColumnLaws C) (eps Q Tcond : ℝ) (L : Fin (S - 1) → ℝ)
    (V : Fin S → ℝ) (x y : Fin S → Fin C → ℝ) (T : Fin S → ℝ) :
    enthVal laws eps Q Tcond L V x y T ⟨0, by omega⟩ =
      L ⟨0, by omega⟩ * laws.fhl (T ⟨1, by omega⟩) (x ⟨1, by omega⟩) -
        V ⟨0, by omega⟩ * laws.fhv (T ⟨0, by omega⟩) (y ⟨0, by omega⟩) + Q := by
  rw [enthVal_def laws]; dsimp only; split_ifs <;> first | rfl | omega

lemma enthVal_mid {j : Fin S} (hj0 : 0 < j.val) (hjS : j.val + 1 < S)
    (laws : ColumnLaws C) (eps Q Tcond : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ)
    (x y : Fin S → Fin C → ℝ) (T : Fin S → ℝ) :
    enthVal laws eps Q Tcond L V x y T j =
      L ⟨j.val, Nat.lt_sub_of_add_lt hjS⟩ * laws.fhl (T ⟨j.val + 1, hjS⟩) (x ⟨j.val + 1, hjS⟩) -
        V j * laws.fhv (T j) (y j) - L ⟨j.val - 1, by have := j.isLt; omega⟩ * laws.fhl (T j) (x j)
        + V ⟨j.val - 1, by have := j.isLt; omega⟩ *
          laws.fhv (T ⟨j.val - 1, by have := j.isLt; omega⟩)
            (y ⟨j.val - 1, by have := j.isLt; omega⟩) := by
  rw [enthVal_def]; split_ifs <;> first | rfl | omega

lemma enthVal_head (hS : 2 ≤ S) (laws : ColumnLaws C) (eps Q Tcond : ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (x y : Fin S → Fin C → ℝ) (T : Fin S → ℝ) :
    enthVal laws eps Q Tcond L V x y T ⟨S - 1, by omega⟩ =
      (1 - eps) * V ⟨S - 1, by omega⟩ * laws.fhl Tcond (y ⟨S - 1, by omega⟩) -
        V ⟨S - 1, by omega⟩ * laws.fhv (T ⟨S - 1, by omega⟩) (y ⟨S - 1, by omega⟩) -
        L ⟨S - 2, by omega⟩ * laws.fhl (T ⟨S - 1, by omega⟩) (x ⟨S - 1, by omega⟩) +
        V ⟨S - 2, by omega⟩ * laws.fhv (T ⟨S - 2, by omega⟩) (y ⟨S - 2, by omega⟩) := by
  rw [enthVal_def laws]; dsimp only; split_ifs <;> try omega
  have hsub : S - 1 - 1 = S - 2 := by omega
  simp_rw [hsub]

lemma auxVal_def (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ)
    (x y δ : Fin S → Fin C → ℝ) (n : Fin S → ℝ) (j : Fin S) :
    auxVal eps L V x y δ n j = (∑ i : Fin C, compNumVal eps L V x y δ j i) / n j := rfl

lemma aebalVal_def (laws : ColumnLaws C) (eps P Q Tcond Pdot : ℝ)
    (n : Fin S → ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ)
    (x y : Fin S → Fin C → ℝ) (T : Fin S → ℝ) (j : Fin S) :
    aebalVal laws eps P Q Tcond Pdot n L V x y T j =
      totMoleVal eps L V j * laws.fhl (T j) (x j) +
        (∑ i : Fin C, aVec laws P (T j) (x j) i * compNumVal eps L V x y 0 j i) +
        n j * bScalar laws P (T j) (x j) * Pdot - enthVal laws eps Q Tcond L V x y T j := rfl

end StageResiduals

section TrajectoryRHS

variable {S C : ℕ}

lemma totMoleRHS_def (ctrl : ColumnControls) (traj : ColumnTrajectory S C) (j : Fin S) (t : ℝ) :
    totMoleRHS ctrl traj j t =
      totMoleVal (ctrl.eps t) (fun k ↦ traj.L k t) (fun k ↦ traj.V k t) j := rfl

lemma compMoleRHS_def (ctrl : ColumnControls) (traj : ColumnTrajectory S C)
    (δ : Fin S → Fin C → ℝ) (j : Fin S) (i : Fin C) (t : ℝ) :
    compMoleRHS ctrl traj δ j i t =
      compNumVal (ctrl.eps t) (fun k ↦ traj.L k t) (fun k ↦ traj.V k t)
        (fun k m ↦ traj.x k m t) (fun k m ↦ traj.y k m t) δ j i / traj.n j t := rfl

lemma origCompMoleRHS_def (ctrl : ColumnControls) (traj : ColumnTrajectory S C)
    (j : Fin S) (i : Fin C) (t : ℝ) :
    origCompMoleRHS ctrl traj j i t =
      origCompVal (ctrl.eps t) (fun k ↦ traj.L k t) (fun k ↦ traj.V k t)
        (fun k m ↦ traj.x k m t) (fun k m ↦ traj.y k m t) j i := rfl

lemma enthRHS_def (laws : ColumnLaws C) (ctrl : ColumnControls) (traj : ColumnTrajectory S C)
    (j : Fin S) (t : ℝ) :
    enthRHS laws ctrl traj j t =
      enthVal laws (ctrl.eps t) (ctrl.Q t) (ctrl.Tcond t) (fun k ↦ traj.L k t)
        (fun k ↦ traj.V k t) (fun k m ↦ traj.x k m t) (fun k m ↦ traj.y k m t)
        (fun k ↦ traj.T k t) j := rfl

end TrajectoryRHS

section SolutionPredicates

variable {S C : ℕ}

lemma solvesBasic_iff (laws : ColumnLaws C) (ctrl : ColumnControls)
    (traj : ColumnTrajectory S C) (I : Set ℝ) :
    SolvesBasic laws ctrl traj I ↔
      (∀ j i, ∀ t ∈ I, HasDerivWithinAt (fun s ↦ traj.n j s * traj.x j i s)
        (origCompMoleRHS ctrl traj j i t) I t) ∧
      (∀ j, ∀ t ∈ I, HasDerivWithinAt (traj.H j) (enthRHS laws ctrl traj j t) I t) ∧
      (∀ j, ∀ t ∈ I, (∑ i : Fin C, traj.y j i t) = 1) ∧
      (∀ j, ∀ t ∈ I, (∑ i : Fin C, traj.x j i t) = 1) ∧
      (∀ j i, ∀ t ∈ I, traj.y j i t = laws.fvle i (ctrl.P t) (traj.T j t) (traj.xVec j t)) ∧
      (∀ j, ∀ t ∈ I, traj.H j t = traj.n j t * laws.fhl (traj.T j t) (traj.xVec j t)) ∧
      (∀ j : Fin (S - 1), ∀ t ∈ I,
        traj.n ⟨j.val + 1, by omega⟩ t = laws.fhold (traj.L j t)) :=
  ⟨fun h ↦ ⟨h.nxDeriv, h.HDeriv, h.ysum, h.xsum, h.ydef, h.edef, h.holdup⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

lemma solvesModBasic_iff (laws : ColumnLaws C) (ctrl : ColumnControls)
    (traj : ColumnTrajectory S C) (I : Set ℝ) :
    SolvesModBasic laws ctrl traj I ↔
      (∀ j, ∀ t ∈ I, HasDerivWithinAt (traj.n j) (totMoleRHS ctrl traj j t) I t) ∧
      (∀ j i, ∀ t ∈ I, HasDerivWithinAt (traj.x j i) (compMoleRHS ctrl traj 0 j i t) I t) ∧
      (∀ j, ∀ t ∈ I, HasDerivWithinAt (traj.H j) (enthRHS laws ctrl traj j t) I t) ∧
      (∀ j, ∀ t ∈ I, (∑ i : Fin C, traj.x j i t) = 1) ∧
      (∀ j i, ∀ t ∈ I, traj.y j i t = laws.fvle i (ctrl.P t) (traj.T j t) (traj.xVec j t)) ∧
      (∀ j, ∀ t ∈ I, traj.H j t = traj.n j t * laws.fhl (traj.T j t) (traj.xVec j t)) ∧
      (∀ j : Fin (S - 1), ∀ t ∈ I,
        traj.n ⟨j.val + 1, by omega⟩ t = laws.fhold (traj.L j t)) :=
  ⟨fun h ↦ ⟨h.nDeriv, h.xDeriv, h.HDeriv, h.xsum, h.ydef, h.edef, h.holdup⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

lemma solvesPerturbed_iff (laws : ColumnLaws C) (ctrl : ColumnControls)
    (traj : ColumnTrajectory S C) (δ : Fin S → Fin C → ℝ) (I : Set ℝ) :
    SolvesPerturbed laws ctrl traj δ I ↔
      (∀ j, ∀ t ∈ I, HasDerivWithinAt (traj.n j) (totMoleRHS ctrl traj j t) I t) ∧
      (∀ (j : Fin S) (i : Fin (C - 1)), ∀ t ∈ I,
        HasDerivWithinAt (traj.x j ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩)
          (compMoleRHS ctrl traj δ j ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩ t) I t) ∧
      (∀ j, ∀ t ∈ I, HasDerivWithinAt (traj.H j) (enthRHS laws ctrl traj j t) I t) ∧
      (∀ j, ∀ t ∈ I, (∑ i : Fin C, traj.x j i t) = 1) ∧
      (∀ j i, ∀ t ∈ I, traj.y j i t = laws.fvle i (ctrl.P t) (traj.T j t) (traj.xVec j t)) ∧
      (∀ j, ∀ t ∈ I, traj.H j t = traj.n j t * laws.fhl (traj.T j t) (traj.xVec j t)) ∧
      (∀ j : Fin (S - 1), ∀ t ∈ I,
        traj.n ⟨j.val + 1, by omega⟩ t = laws.fhold (traj.L j t)) ∧
      (∀ j, ∀ t ∈ I, auxVal (ctrl.eps t) (fun k ↦ traj.L k t) (fun k ↦ traj.V k t)
        (fun k m ↦ traj.x k m t) (fun k m ↦ traj.y k m t) δ (fun k ↦ traj.n k t) j = 0) :=
  ⟨fun h ↦ ⟨h.nDeriv, h.xDeriv, h.HDeriv, h.xsum, h.ydef, h.edef, h.holdup, h.auxZero⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

lemma solvesRelaxed_iff (laws : ColumnLaws C) (ctrl : ColumnControls)
    (traj : ColumnTrajectory S C) (slack : Fin S → ℝ → ℝ) (I : Set ℝ) :
    SolvesRelaxed laws ctrl traj slack I ↔
      SolvesUnpert laws ctrl traj I ∧ ∀ j, ∀ t ∈ I, (∑ i : Fin C, traj.y j i t) = 1 + slack j t :=
  ⟨fun h ↦ ⟨h.unpert, h.slackEq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

lemma solvesAlternative_iff (laws : ColumnLaws C) (ctrl : ColumnControls)
    (traj : ColumnTrajectory S C) (I : Set ℝ) :
    SolvesAlternative laws ctrl traj I ↔
      (∀ t ∈ I, DifferentiableWithinAt ℝ ctrl.P I t) ∧
      (∀ j, ∀ t ∈ I, HasDerivWithinAt (traj.n j) (totMoleRHS ctrl traj j t) I t) ∧
      (∀ (j : Fin S) (i : Fin (C - 1)), ∀ t ∈ I,
        HasDerivWithinAt (traj.x j ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩)
          (compMoleRHS ctrl traj 0 j ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩ t) I t) ∧
      (∀ j, ∀ t ∈ I, aebalVal laws (ctrl.eps t) (ctrl.P t) (ctrl.Q t) (ctrl.Tcond t)
        (derivWithin ctrl.P I t) (fun k ↦ traj.n k t) (fun k ↦ traj.L k t) (fun k ↦ traj.V k t)
        (fun k m ↦ traj.x k m t) (fun k m ↦ traj.y k m t) (fun k ↦ traj.T k t) j = 0) ∧
      (∀ j, ∀ t ∈ I, (∑ i : Fin C, traj.x j i t) = 1) ∧
      (∀ j i, ∀ t ∈ I, traj.y j i t = laws.fvle i (ctrl.P t) (traj.T j t) (traj.xVec j t)) ∧
      (∀ j, ∀ t ∈ I, traj.H j t = traj.n j t * laws.fhl (traj.T j t) (traj.xVec j t)) ∧
      (∀ j : Fin (S - 1), ∀ t ∈ I,
        traj.n ⟨j.val + 1, by omega⟩ t = laws.fhold (traj.L j t)) ∧
      (∀ j, ∀ t ∈ I, (∑ i : Fin C, laws.fvle i (ctrl.P t) (traj.T j t) (traj.xVec j t)) = 1) :=
  ⟨fun h ↦ ⟨h.ctrlPdiff, h.nDeriv, h.xDeriv, h.aebal, h.xsum, h.ydef, h.edef, h.holdup, h.ysumVle⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

end SolutionPredicates

end Papers.arxiv_2506_21483

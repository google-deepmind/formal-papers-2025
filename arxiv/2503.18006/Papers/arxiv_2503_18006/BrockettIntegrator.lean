module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Victoria Grushkovskaya,
   "On classical solutions in the stabilization problem for nonholonomic control systems with
   time-varying feedback laws", arXiv:2503.18006 (v2), https://arxiv.org/abs/2503.18006, DOI:
   https://doi.org/10.1109/CDC57313.2025.11312233. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18006.Stabilization
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases

/-!
# Multidimensional Brockett Integrator Case Study

Formalizes Section 3 of `arXiv:2503.18006v2`: the 10-state, 4-input
multidimensional Brockett integrator `(3.1)`, its degree-2 bracket-generating
property `(3.2)` (`[f_i, f_j](x) = 2 e_r`), step-2 nilpotency, non-resonant frequency assignment
`κ = (1, 2, 3, 4, 5, 6)`, time-varying feedback design `(3.3)`–`(3.5)`, Lyapunov drift bounds
`(3.6)`–`(3.7)`, joint
non-vacuity instantiation of Theorem 1 on this genuine 10-dimensional system, and compiling
counterexamples for `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2503_18006.brockettFields`, `Papers.arxiv_2503_18006.brockettPairs`,
  `Papers.arxiv_2503_18006.brockettKappa`: the 4 control vector fields on `ℝ¹⁰`, the 6 index
  pairs `S`, and the frequency multipliers `κ = (1, 2, 3, 4, 5, 6)`.
* `Papers.arxiv_2503_18006.brockett_lieBracket_eq` and
  `Papers.arxiv_2503_18006.brockett_nilpotent`: `[f_i, f_j](x) = 2 e_r` and vanishing of all
  iterated Lie brackets `[f_k, [f_i, f_j]](x) = 0`.
* `Papers.arxiv_2503_18006.brockett_isBracketGenerating`: degree-2 bracket-generating rank
  condition `(3.2)` on `ℝ¹⁰`.
* `Papers.arxiv_2503_18006.brockett_lyapunovMainPart_p1` and
  `Papers.arxiv_2503_18006.brockett_p1_negDef_iff`: exact formula for `W(x)` at `p = 1` and its
  sharp negative-definiteness threshold `0 < |γ| < 2 / √3`.
* `Papers.arxiv_2503_18006.brockett_lyapunovMainPart_p3_ball_bound` and
  `Papers.arxiv_2503_18006.brockett_stabcond_m`: general `p > 1` stability condition on
  `D_H = {x ∈ ℝ¹⁰ | ‖x̃‖ < H}` and `p = 3` Lyapunov upper bound `(3.6)` on `Metric.ball 0 1`.
* `Papers.arxiv_2503_18006.brockett_erratum_p3_not_global_negDef`: formal refutation of global
  negative definiteness of `W(x)` on `ℝ¹⁰` at `p = 3` (`classical-preprint.tex:587`).
-/

@[expose] public section

noncomputable section

open Set Real Filter VectorField
open scoped Topology

namespace Papers.arxiv_2503_18006

/-! ### 1. Control Vector Fields, Lie Brackets, and Nilpotency `(3.1)`–`(3.2)` -/

/-- Construct a vector in `EuclideanSpace ℝ (Fin n)` from its coordinate tuple. -/
def vecOf {n : ℕ} (c : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 c

@[simp]
lemma vecOf_apply {n : ℕ} (c : Fin n → ℝ) (i : Fin n) :
    vecOf c i = c i := rfl

/-- The four control vector fields `f_1, f_2, f_3, f_4` (0-indexed `0..3`) of the 10-state
multidimensional Brockett integrator `(3.1)`. -/
def brockettFields : Fin 4 → EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ (Fin 10)
  | 0, x => vecOf ![1, 0, 0, 0, -x 1, -x 2, -x 3, 0, 0, 0]
  | 1, x => vecOf ![0, 1, 0, 0, x 0, 0, 0, -x 2, -x 3, 0]
  | 2, x => vecOf ![0, 0, 1, 0, 0, x 0, 0, x 1, 0, -x 3]
  | 3, x => vecOf ![0, 0, 0, 1, 0, 0, x 0, 0, x 1, x 2]

lemma brockettFields_zero (x : EuclideanSpace ℝ (Fin 10)) :
    brockettFields 0 x = vecOf ![1, 0, 0, 0, -x 1, -x 2, -x 3, 0, 0, 0] := rfl

lemma brockettFields_one (x : EuclideanSpace ℝ (Fin 10)) :
    brockettFields 1 x = vecOf ![0, 1, 0, 0, x 0, 0, 0, -x 2, -x 3, 0] := rfl

lemma brockettFields_two (x : EuclideanSpace ℝ (Fin 10)) :
    brockettFields 2 x = vecOf ![0, 0, 1, 0, 0, x 0, 0, x 1, 0, -x 3] := rfl

lemma brockettFields_three (x : EuclideanSpace ℝ (Fin 10)) :
    brockettFields 3 x = vecOf ![0, 0, 0, 1, 0, 0, x 0, 0, x 1, x 2] := rfl

lemma brockettFields_def (k : Fin 4) (x : EuclideanSpace ℝ (Fin 10)) :
    brockettFields k x =
      if k = 0 then vecOf ![1, 0, 0, 0, -x 1, -x 2, -x 3, 0, 0, 0]
      else if k = 1 then vecOf ![0, 1, 0, 0, x 0, 0, 0, -x 2, -x 3, 0]
      else if k = 2 then vecOf ![0, 0, 1, 0, 0, x 0, 0, x 1, 0, -x 3]
      else vecOf ![0, 0, 0, 1, 0, 0, x 0, 0, x 1, x 2] := by
  fin_cases k <;> rfl

/-- The six index pairs `S = {(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)}` in `(3.2)`. -/
def brockettPairs : Finset (Fin 4 × Fin 4) :=
  {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}

lemma brockettPairs_def :
    brockettPairs = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := rfl

/-- The frequency multipliers `κ_{(0,1)} = 1, …, κ_{(2,3)} = 6` in Section 3. -/
def brockettKappa : Fin 4 × Fin 4 → ℕ
  | (0, 1) => 1
  | (0, 2) => 2
  | (0, 3) => 3
  | (1, 2) => 4
  | (1, 3) => 5
  | (2, 3) => 6
  | _ => 0

lemma brockettKappa_01 : brockettKappa (0, 1) = 1 := rfl

lemma brockettKappa_def (I : Fin 4 × Fin 4) :
    brockettKappa I =
      if I = (0, 1) then 1
      else if I = (0, 2) then 2
      else if I = (0, 3) then 3
      else if I = (1, 2) then 4
      else if I = (1, 3) then 5
      else if I = (2, 3) then 6
      else 0 := by
  rcases I with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

/-- Target coordinate index `r ∈ {4, …, 9}` (corresponding to `e_5, …, e_{10}`) associated with
each pair `I ∈ brockettPairs`. -/
def brockettTargetIdx : Fin 4 × Fin 4 → Fin 10
  | (0, 1) => 4
  | (0, 2) => 5
  | (0, 3) => 6
  | (1, 2) => 7
  | (1, 3) => 8
  | (2, 3) => 9
  | _ => 0

lemma brockettTargetIdx_01 : brockettTargetIdx (0, 1) = 4 := rfl
lemma brockettTargetIdx_02 : brockettTargetIdx (0, 2) = 5 := rfl
lemma brockettTargetIdx_03 : brockettTargetIdx (0, 3) = 6 := rfl
lemma brockettTargetIdx_12 : brockettTargetIdx (1, 2) = 7 := rfl
lemma brockettTargetIdx_13 : brockettTargetIdx (1, 3) = 8 := rfl
lemma brockettTargetIdx_23 : brockettTargetIdx (2, 3) = 9 := rfl

lemma brockettTargetIdx_def (I : Fin 4 × Fin 4) :
    brockettTargetIdx I =
      if I = (0, 1) then 4
      else if I = (0, 2) then 5
      else if I = (0, 3) then 6
      else if I = (1, 2) then 7
      else if I = (1, 3) then 8
      else if I = (2, 3) then 9
      else 0 := by
  rcases I with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

lemma brockettKappa_isNonresonant : IsNonresonant brockettPairs brockettKappa :=
  ⟨by decide, by decide⟩

/-- Each vector field `brockettFields k` is smooth (`ContDiff ℝ ⊤`). -/
lemma brockettFields_contDiff (k : Fin 4) : ContDiff ℝ ⊤ (brockettFields k) := by
  have hp : ∀ i : Fin 10, ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 10) ↦ x i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ).contDiff
  have hconst : ∀ (c : ℝ) (j : Fin 10),
      ContDiff ℝ ⊤ (fun _ : EuclideanSpace ℝ (Fin 10) ↦ c • EuclideanSpace.single j (1 : ℝ)) :=
    fun _ _ ↦ contDiff_const
  have hpos : ∀ (i j : Fin 10),
      ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 10) ↦ y i • EuclideanSpace.single j (1 : ℝ)) :=
    fun i j ↦ (hp i).smul contDiff_const
  have hneg : ∀ (i j : Fin 10),
      ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 10) ↦ (-y i) • EuclideanSpace.single j (1 : ℝ)) :=
    fun i j ↦ (hp i).neg.smul contDiff_const
  rcases k with ⟨_ | _ | _ | _ | _, hk⟩
  · have heq : brockettFields 0 = fun y ↦
        (1 : ℝ) • EuclideanSpace.single 0 1 + (-y 1) • EuclideanSpace.single 4 1 +
        (-y 2) • EuclideanSpace.single 5 1 + (-y 3) • EuclideanSpace.single 6 1 := by
      ext y i; fin_cases i <;> simp [brockettFields]
    rw [show (⟨0, hk⟩ : Fin 4) = 0 from rfl, heq]
    exact (((hconst 1 0).add (hneg 1 4)).add (hneg 2 5)).add (hneg 3 6)
  · have heq : brockettFields 1 = fun y ↦
        (1 : ℝ) • EuclideanSpace.single 1 1 + (y 0) • EuclideanSpace.single 4 1 +
        (-y 2) • EuclideanSpace.single 7 1 + (-y 3) • EuclideanSpace.single 8 1 := by
      ext y i; fin_cases i <;> simp [brockettFields]
    rw [show (⟨1, hk⟩ : Fin 4) = 1 from rfl, heq]
    exact (((hconst 1 1).add (hpos 0 4)).add (hneg 2 7)).add (hneg 3 8)
  · have heq : brockettFields 2 = fun y ↦
        (1 : ℝ) • EuclideanSpace.single 2 1 + (y 0) • EuclideanSpace.single 5 1 +
        (y 1) • EuclideanSpace.single 7 1 + (-y 3) • EuclideanSpace.single 9 1 := by
      ext y i; fin_cases i <;> simp [brockettFields]
    rw [show (⟨2, hk⟩ : Fin 4) = 2 from rfl, heq]
    exact (((hconst 1 2).add (hpos 0 5)).add (hpos 1 7)).add (hneg 3 9)
  · have heq : brockettFields 3 = fun y ↦
        (1 : ℝ) • EuclideanSpace.single 3 1 + (y 0) • EuclideanSpace.single 6 1 +
        (y 1) • EuclideanSpace.single 8 1 + (y 2) • EuclideanSpace.single 9 1 := by
      ext y i; fin_cases i <;> simp [brockettFields]
    rw [show (⟨3, hk⟩ : Fin 4) = 3 from rfl, heq]
    exact (((hconst 1 3).add (hpos 0 6)).add (hpos 1 8)).add (hpos 2 9)
  · omega

/-- Fréchet derivative of `brockettFields k` at `x` applied to `v`. -/
lemma brockettFields_fderiv (k : Fin 4) (x v : EuclideanSpace ℝ (Fin 10)) :
    fderiv ℝ (brockettFields k) x v =
      match k with
      | 0 => vecOf ![0, 0, 0, 0, -v 1, -v 2, -v 3, 0, 0, 0]
      | 1 => vecOf ![0, 0, 0, 0, v 0, 0, 0, -v 2, -v 3, 0]
      | 2 => vecOf ![0, 0, 0, 0, 0, v 0, 0, v 1, 0, -v 3]
      | 3 => vecOf ![0, 0, 0, 0, 0, 0, v 0, 0, v 1, v 2] := by
  have hlin : ∀ i : Fin 10,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 10) ↦ y i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ) x := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ).hasFDerivAt
  have hconst : ∀ (c : ℝ) (j : Fin 10),
      HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 10) ↦ c • EuclideanSpace.single j (1 : ℝ))
        (0 : EuclideanSpace ℝ (Fin 10) →L[ℝ] EuclideanSpace ℝ (Fin 10)) x :=
    fun c j ↦ hasFDerivAt_const _ x
  have hpos : ∀ (i j : Fin 10),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 10) ↦ y i • EuclideanSpace.single j (1 : ℝ))
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single j (1 : ℝ))) x :=
    fun i j ↦ (hlin i).smul_const _
  have hneg : ∀ (i j : Fin 10),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 10) ↦ (-y i) • EuclideanSpace.single j (1 : ℝ))
        ((-(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.single j (1 : ℝ))) x :=
    fun i j ↦ (hlin i).neg.smul_const _
  rcases k with ⟨_ | _ | _ | _ | _, hk⟩
  · have heq : brockettFields 0 =
        (((fun _ : EuclideanSpace ℝ (Fin 10) ↦
            (1 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 10))) +
          fun y ↦ (-y 1) • EuclideanSpace.single 4 1) +
          fun y ↦ (-y 2) • EuclideanSpace.single 5 1) +
          fun y ↦ (-y 3) • EuclideanSpace.single 6 1 := by
      ext y i; fin_cases i <;> simp [brockettFields]
    have hd := ((((hconst 1 0).add (hneg 1 4)).add (hneg 2 5)).add (hneg 3 6))
    rw [show (⟨0, hk⟩ : Fin 4) = 0 from rfl, heq, hd.fderiv]
    ext i; fin_cases i <;> simp
  · have heq : brockettFields 1 =
        (((fun _ : EuclideanSpace ℝ (Fin 10) ↦
            (1 : ℝ) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 10))) +
          fun y ↦ (y 0) • EuclideanSpace.single 4 1) +
          fun y ↦ (-y 2) • EuclideanSpace.single 7 1) +
          fun y ↦ (-y 3) • EuclideanSpace.single 8 1 := by
      ext y i; fin_cases i <;> simp [brockettFields]
    have hd := ((((hconst 1 1).add (hpos 0 4)).add (hneg 2 7)).add (hneg 3 8))
    rw [show (⟨1, hk⟩ : Fin 4) = 1 from rfl, heq, hd.fderiv]
    ext i; fin_cases i <;> simp
  · have heq : brockettFields 2 =
        (((fun _ : EuclideanSpace ℝ (Fin 10) ↦
            (1 : ℝ) • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 10))) +
          fun y ↦ (y 0) • EuclideanSpace.single 5 1) +
          fun y ↦ (y 1) • EuclideanSpace.single 7 1) +
          fun y ↦ (-y 3) • EuclideanSpace.single 9 1 := by
      ext y i; fin_cases i <;> simp [brockettFields]
    have hd := ((((hconst 1 2).add (hpos 0 5)).add (hpos 1 7)).add (hneg 3 9))
    rw [show (⟨2, hk⟩ : Fin 4) = 2 from rfl, heq, hd.fderiv]
    ext i; fin_cases i <;> simp
  · have heq : brockettFields 3 =
        (((fun _ : EuclideanSpace ℝ (Fin 10) ↦
            (1 : ℝ) • (EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 10))) +
          fun y ↦ (y 0) • EuclideanSpace.single 6 1) +
          fun y ↦ (y 1) • EuclideanSpace.single 8 1) +
          fun y ↦ (y 2) • EuclideanSpace.single 9 1 := by
      ext y i; fin_cases i <;> simp [brockettFields]
    have hd := ((((hconst 1 3).add (hpos 0 6)).add (hpos 1 8)).add (hpos 2 9))
    rw [show (⟨3, hk⟩ : Fin 4) = 3 from rfl, heq, hd.fderiv]
    ext i; fin_cases i <;> simp
  · omega

/-- Explicit Lie brackets `[f_i, f_j](x) = 2 e_r` for the six pairs `I = (i, j) ∈ brockettPairs`
in Section 3: `[f_0, f_1] = 2 e_4`, `[f_0, f_2] = 2 e_5`, `[f_0, f_3] = 2 e_6`,
`[f_1, f_2] = 2 e_7`, `[f_1, f_3] = 2 e_8`, `[f_2, f_3] = 2 e_9`. -/
theorem brockett_lieBracket_eq {I : Fin 4 × Fin 4} (hI : I ∈ brockettPairs)
    (x : EuclideanSpace ℝ (Fin 10)) :
    VectorField.lieBracket ℝ (brockettFields I.1) (brockettFields I.2) x =
      (2 : ℝ) • EuclideanSpace.single (brockettTargetIdx I) 1 := by
  simp only [brockettPairs, Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [← vecFieldDeriv_sub_symm]
      simp only [vecFieldDeriv_def, brockettFields_fderiv, brockettTargetIdx]
      ext m
      fin_cases m <;> simp [brockettFields]; norm_num

/-- **Step-2 nilpotency of `(3.1)`**: all iterated Lie brackets `[f_k, [f_i, f_j]](x)` vanish
identically on `ℝ¹⁰` for every `I = (i, j) ∈ brockettPairs` and every `k ∈ Fin 4`. -/
theorem brockett_nilpotent {I : Fin 4 × Fin 4} (hI : I ∈ brockettPairs) (k : Fin 4)
    (x : EuclideanSpace ℝ (Fin 10)) :
    VectorField.lieBracket ℝ (brockettFields k)
      (VectorField.lieBracket ℝ (brockettFields I.1) (brockettFields I.2)) x = 0 := by
  have hconst : VectorField.lieBracket ℝ (brockettFields I.1) (brockettFields I.2) =
      fun _ ↦ (2 : ℝ) • EuclideanSpace.single (brockettTargetIdx I) 1 :=
    funext (brockett_lieBracket_eq hI)
  rw [← vecFieldDeriv_sub_symm]
  simp only [vecFieldDeriv_def, hconst]
  simp only [brockettPairs, Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases k <;>
    · simp only [brockettFields_fderiv, brockettTargetIdx]
      ext i; fin_cases i <;> simp

/-- Expansion of a sum over `Fin 10`. -/
lemma sum_fin10 (f : Fin 10 → ℝ) :
    ∑ j : Fin 10, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ]
  ring

/-- **Degree-2 bracket-generating condition `(3.2)`**: the 4 control vector fields `f_0, …, f_3`
and the 6 Lie brackets `[f_i, f_j]` (`(i, j) ∈ S`) span `ℝ¹⁰` at every `x ∈ ℝ¹⁰`. -/
theorem brockett_isBracketGenerating :
    IsBracketGenerating 4 10 brockettFields brockettPairs univ := by
  refine ⟨?_, by decide, fun x _ ↦ ?_⟩
  · intro I hI
    simp only [brockettPairs, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ m : Fin 10, v m • EuclideanSpace.single m (1 : ℝ) := by
    ext i
    simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.single_apply]
  rw [hv]
  refine Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ ?_
  set G := Submodule.span ℝ (Set.range (fun k ↦ brockettFields k x) ∪
    (fun I : Fin 4 × Fin 4 ↦
      VectorField.lieBracket ℝ (brockettFields I.1) (brockettFields I.2) x) ''
      (brockettPairs : Set (Fin 4 × Fin 4)))
  have hbr : ∀ I ∈ brockettPairs, EuclideanSpace.single (brockettTargetIdx I) (1 : ℝ) ∈ G := by
    intro I hI
    have hmem : VectorField.lieBracket ℝ (brockettFields I.1) (brockettFields I.2) x ∈ G :=
      Submodule.subset_span (Or.inr ⟨I, hI, rfl⟩)
    rw [brockett_lieBracket_eq hI x] at hmem
    have hsmul := Submodule.smul_mem G (1 / 2 : ℝ) hmem
    simpa [smul_smul] using hsmul
  have he4 : EuclideanSpace.single 4 (1 : ℝ) ∈ G := hbr (0, 1) (by decide)
  have he5 : EuclideanSpace.single 5 (1 : ℝ) ∈ G := hbr (0, 2) (by decide)
  have he6 : EuclideanSpace.single 6 (1 : ℝ) ∈ G := hbr (0, 3) (by decide)
  have he7 : EuclideanSpace.single 7 (1 : ℝ) ∈ G := hbr (1, 2) (by decide)
  have he8 : EuclideanSpace.single 8 (1 : ℝ) ∈ G := hbr (1, 3) (by decide)
  have he9 : EuclideanSpace.single 9 (1 : ℝ) ∈ G := hbr (2, 3) (by decide)
  have hf : ∀ k : Fin 4, brockettFields k x ∈ G := fun k ↦
    Submodule.subset_span (Or.inl ⟨k, rfl⟩)
  fin_cases m <;> dsimp only
  · have h0 : EuclideanSpace.single 0 (1 : ℝ) = brockettFields 0 x +
        x 1 • EuclideanSpace.single 4 1 + x 2 • EuclideanSpace.single 5 1 +
        x 3 • EuclideanSpace.single 6 1 := by
      ext i; fin_cases i <;> simp [brockettFields]
    rw [show (⟨0, by decide⟩ : Fin 10) = 0 from rfl, h0]
    exact G.add_mem (G.add_mem (G.add_mem (hf 0) (G.smul_mem _ he4)) (G.smul_mem _ he5))
      (G.smul_mem _ he6)
  · have h1 : EuclideanSpace.single 1 (1 : ℝ) = brockettFields 1 x -
        x 0 • EuclideanSpace.single 4 1 + x 2 • EuclideanSpace.single 7 1 +
        x 3 • EuclideanSpace.single 8 1 := by
      ext i; fin_cases i <;> simp [brockettFields]
    rw [show (⟨1, by decide⟩ : Fin 10) = 1 from rfl, h1]
    exact G.add_mem (G.add_mem (G.sub_mem (hf 1) (G.smul_mem _ he4)) (G.smul_mem _ he7))
      (G.smul_mem _ he8)
  · have h2 : EuclideanSpace.single 2 (1 : ℝ) = brockettFields 2 x -
        x 0 • EuclideanSpace.single 5 1 - x 1 • EuclideanSpace.single 7 1 +
        x 3 • EuclideanSpace.single 9 1 := by
      ext i; fin_cases i <;> simp [brockettFields]
    rw [show (⟨2, by decide⟩ : Fin 10) = 2 from rfl, h2]
    exact G.add_mem (G.sub_mem (G.sub_mem (hf 2) (G.smul_mem _ he5)) (G.smul_mem _ he7))
      (G.smul_mem _ he9)
  · have h3 : EuclideanSpace.single 3 (1 : ℝ) = brockettFields 3 x -
        x 0 • EuclideanSpace.single 6 1 - x 1 • EuclideanSpace.single 8 1 -
        x 2 • EuclideanSpace.single 9 1 := by
      ext i; fin_cases i <;> simp [brockettFields]
    rw [show (⟨3, by decide⟩ : Fin 10) = 3 from rfl, h3]
    exact G.sub_mem (G.sub_mem (G.sub_mem (hf 3) (G.smul_mem _ he6)) (G.smul_mem _ he8))
      (G.smul_mem _ he9)
  · exact he4
  · exact he5
  · exact he6
  · exact he7
  · exact he8
  · exact he9

/-! ### 2. Lyapunov Candidate `V(x)` and Time-Varying Feedback `(3.3)`–`(3.5)` -/

/-- Lyapunov function candidate `V(x) = (1/2) ∑_{j=0}^3 x_j² + (1/(2p)) ∑_{j=4}^9 x_j^{2p}`
in Section 3 (`p ≥ 1`). -/
def brockettLyapunov (p : ℝ) (x : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  (1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) +
    (1 / (2 * p)) * (|x 4| ^ (2 * p) + |x 5| ^ (2 * p) + |x 6| ^ (2 * p) +
      |x 7| ^ (2 * p) + |x 8| ^ (2 * p) + |x 9| ^ (2 * p))

lemma brockettLyapunov_def (p : ℝ) (x : EuclideanSpace ℝ (Fin 10)) :
    brockettLyapunov p x =
      (1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) +
        (1 / (2 * p)) * (|x 4| ^ (2 * p) + |x 5| ^ (2 * p) + |x 6| ^ (2 * p) +
          |x 7| ^ (2 * p) + |x 8| ^ (2 * p) + |x 9| ^ (2 * p)) := rfl

/-- Drift feedback functions `v_k^0(x) = -x_k` (`k ∈ Fin 4`) in `(3.3)`. -/
def brockettV0 (k : Fin 4) (x : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  -x (k.castAdd 6)

/-- Virtual bracket controls `v^I(x) = -(1/2) sign(x_r) |x_r|^{2p - 1}` in `(3.5)`. -/
def brockettVTilde (p : ℝ) (I : Fin 4 × Fin 4) (x : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  -(1 / 2) * Real.sign (x (brockettTargetIdx I)) *
    |x (brockettTargetIdx I)| ^ (2 * p - 1)

/-- Feedback amplitude functions `v_k^I(x)` in `(3.5)`:
`v_i^I(x) = √|v^I(x)|`, `v_j^I(x) = √|v^I(x)| sign(v^I(x))` for `I = (i, j) ∈ brockettPairs`. -/
def brockettVI (p : ℝ) (I : Fin 4 × Fin 4) (k : Fin 4)
    (x : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  if I ∈ brockettPairs then
    if k = I.1 then Real.sqrt |brockettVTilde p I x|
    else if k = I.2 then Real.sqrt |brockettVTilde p I x| * Real.sign (brockettVTilde p I x)
    else 0
  else 0

lemma brockettVI_def (p : ℝ) (I : Fin 4 × Fin 4) (k : Fin 4)
    (x : EuclideanSpace ℝ (Fin 10)) :
    brockettVI p I k x =
      if I ∈ brockettPairs then
        if k = I.1 then Real.sqrt |brockettVTilde p I x|
        else if k = I.2 then Real.sqrt |brockettVTilde p I x| * Real.sign (brockettVTilde p I x)
        else 0
      else 0 := rfl

/-- Autonomous closed-loop drift vector field `g_0(x) = -(x_0, x_1, x_2, x_3, 0, …, 0)^⊤`
in `(3.4)`. -/
def brockettG0 (x : EuclideanSpace ℝ (Fin 10)) : EuclideanSpace ℝ (Fin 10) :=
  closedLoopDrift brockettFields brockettV0 x

/-- Oscillatory vector fields `g_k^I(x) = v_k^I(x) f_k(x)` in `(3.4)`. -/
def brockettGI (p : ℝ) (I : Fin 4 × Fin 4) (k : Fin 4)
    (x : EuclideanSpace ℝ (Fin 10)) : EuclideanSpace ℝ (Fin 10) :=
  closedLoopOscField brockettFields (brockettVI p) I k x

lemma brockettGI_def (p : ℝ) (I : Fin 4 × Fin 4) (k : Fin 4) :
    brockettGI p I k = closedLoopOscField brockettFields (brockettVI p) I k := rfl

lemma brockettG0_eq (x : EuclideanSpace ℝ (Fin 10)) :
    brockettG0 x = vecOf ![-x 0, -x 1, -x 2, -x 3, 0, 0, 0, 0, 0, 0] := by
  ext m
  fin_cases m <;>
    simp [brockettG0, closedLoopDrift_def, brockettV0, brockettFields, Fin.sum_univ_succ] <;>
    ring

/-! ### 3. Case `p = 1`: Exact `W(x)` and Sharp Threshold `0 < |γ| < 2/√3` -/

/-- Derivative of `t ↦ √(|t| / 2)` at `t ≠ 0`. -/
private lemma hasDerivAt_sqrt_half_abs {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (|s| / 2))
      (Real.sign t / (4 * Real.sqrt (|t| / 2))) t := by
  have hpos : 0 < |t| / 2 := div_pos (abs_pos.mpr ht) two_pos
  have habs : HasDerivAt (fun s : ℝ ↦ |s|) (Real.sign t) t := by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · rw [Real.sign_of_neg hlt]
      refine ((hasDerivAt_id t).neg).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact abs_of_neg hs
    · exact absurd rfl ht
    · rw [Real.sign_of_pos hgt]
      refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact abs_of_pos hs
  have hdiv : HasDerivAt (fun s : ℝ ↦ |s| / 2) (Real.sign t / 2) t := habs.div_const 2
  have hsq := (Real.hasDerivAt_sqrt hpos.ne').comp t hdiv
  convert hsq using 1 <;> [rfl; ring]

/-- Derivative of `t ↦ -sign(t) * √(|t| / 2)` at `t ≠ 0`. -/
private lemma hasDerivAt_neg_sign_sqrt_half_abs {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ -Real.sign s * Real.sqrt (|s| / 2))
      (-1 / (4 * Real.sqrt (|t| / 2))) t := by
  have hsign_const : ∀ᶠ s in 𝓝 t, Real.sign s = Real.sign t := by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · filter_upwards [Iio_mem_nhds hlt] with s hs
      rw [Real.sign_of_neg hs, Real.sign_of_neg hlt]
    · exact absurd rfl ht
    · filter_upwards [Ioi_mem_nhds hgt] with s hs
      rw [Real.sign_of_pos hs, Real.sign_of_pos hgt]
  have hd : HasDerivAt (fun s : ℝ ↦ -Real.sign t * Real.sqrt (|s| / 2))
      (-Real.sign t * (Real.sign t / (4 * Real.sqrt (|t| / 2)))) t :=
    (hasDerivAt_sqrt_half_abs ht).const_mul (-Real.sign t)
  have hd' : HasDerivAt (fun s : ℝ ↦ -Real.sign s * Real.sqrt (|s| / 2))
      (-Real.sign t * (Real.sign t / (4 * Real.sqrt (|t| / 2)))) t := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hsign_const] with s hs
    rw [hs]
  have hsign_sq : Real.sign t * Real.sign t = 1 := by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · simp [Real.sign_of_neg hlt]
    · exact absurd rfl ht
    · simp [Real.sign_of_pos hgt]
  have hval : -Real.sign t * (Real.sign t / (4 * Real.sqrt (|t| / 2))) =
      -1 / (4 * Real.sqrt (|t| / 2)) := by
    calc -Real.sign t * (Real.sign t / (4 * Real.sqrt (|t| / 2)))
        = -(Real.sign t * Real.sign t) / (4 * Real.sqrt (|t| / 2)) := by ring
      _ = -1 / (4 * Real.sqrt (|t| / 2)) := by rw [hsign_sq]
  rwa [hval] at hd'

/-- Derivative of `brockettLyapunov 1` at `x` applied to `v` equals `∑ x_j v_j`. -/
private lemma fderiv_brockettLyapunov_p1 (x v : EuclideanSpace ℝ (Fin 10)) :
    fderiv ℝ (brockettLyapunov 1) x v = ∑ j : Fin 10, x j * v j := by
  have hV1 : brockettLyapunov 1 = fun y : EuclideanSpace ℝ (Fin 10) ↦
      (1 / 2) * ∑ j : Fin 10, (y j) ^ 2 := by
    ext y
    simp only [brockettLyapunov, sum_fin10, mul_one, Real.rpow_two, sq_abs]
    ring
  rw [hV1]
  have hdV : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 10) ↦
      (1 / 2) * ∑ j : Fin 10, (y j) ^ 2)
      ((1 / 2 : ℝ) • ∑ j : Fin 10,
        (2 * x j) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ)) x := by
    refine HasFDerivAt.const_mul ?_ (1 / 2)
    have hsum_fn : (fun y : EuclideanSpace ℝ (Fin 10) ↦ ∑ j : Fin 10, (y j) ^ 2) =
        ∑ j : Fin 10, fun y : EuclideanSpace ℝ (Fin 10) ↦ (y j) ^ 2 := by
      ext y; simp
    rw [hsum_fn]
    refine HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ ?_
    have hj :=
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
    simpa [Nat.cast_ofNat, mul_comm] using hj
  rw [hdV.fderiv]
  simp only [smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (1 / 2) * ((2 * x j) * v j) = x j * v j
  ring

/-- Single-pair bracket contribution `L_{[g_i^I, g_j^I]} V(x)` for `p = 1` when `x_r ≠ 0`. -/
private lemma brockett_pair_bracket_p1 {I : Fin 4 × Fin 4} (hI : I ∈ brockettPairs)
    {x : EuclideanSpace ℝ (Fin 10)} (hx : x (brockettTargetIdx I) ≠ 0) :
    lieDeriv (VectorField.lieBracket ℝ (brockettGI 1 I I.1) (brockettGI 1 I I.2))
      (brockettLyapunov 1) x =
      -x (brockettTargetIdx I) ^ 2 -
        (1 / 4) *
          (fderiv ℝ (brockettLyapunov 1) x (brockettFields I.2 x) *
            (brockettFields I.1 x (brockettTargetIdx I)) -
           Real.sign (x (brockettTargetIdx I)) ^ 2 *
            fderiv ℝ (brockettLyapunov 1) x (brockettFields I.1 x) *
            (brockettFields I.2 x (brockettTargetIdx I))) := by
  set r := brockettTargetIdx I
  have hne : I.1 ≠ I.2 := by
    simp only [brockettPairs, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hv1_eq : brockettVI 1 I I.1 = fun y ↦ Real.sqrt (|y r| / 2) := by
    ext y
    simp only [brockettVI, hI, ↓reduceIte, brockettVTilde, r]
    congr 1
    norm_num
    rcases lt_trichotomy (y r) 0 with hlt | heq0 | hgt
    · rw [Real.sign_of_neg hlt]; norm_num; ring
    · rw [heq0]; simp
    · rw [Real.sign_of_pos hgt]; norm_num; ring
  have hv2_eq : brockettVI 1 I I.2 = fun y ↦ -Real.sign (y r) * Real.sqrt (|y r| / 2) := by
    ext y
    simp only [brockettVI, hI, ↓reduceIte, Ne.symm hne]
    have hvt_y : brockettVTilde 1 I y = -(1 / 2) * y r := by
      simp only [brockettVTilde, r]
      norm_num
      rcases lt_trichotomy (y r) 0 with hlt | heq0 | hgt
      · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
      · rw [heq0]; simp
      · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
    rw [hvt_y]
    have habs_y : |-(1 / 2) * y r| = |y r| / 2 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    rw [habs_y]
    rcases lt_trichotomy (y r) 0 with hlt | heq0 | hgt
    · have hneg : -(1 / 2) * y r > 0 := by linarith
      rw [Real.sign_of_neg hlt, Real.sign_of_pos hneg]; ring
    · rw [heq0]; simp
    · have hneg : -(1 / 2) * y r < 0 := by linarith
      rw [Real.sign_of_pos hgt, Real.sign_of_neg hneg]; ring
  have hcoord_r : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 10) ↦ y r)
      (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ).hasFDerivAt
  have hdv1 : DifferentiableAt ℝ (brockettVI 1 I I.1) x := by
    rw [hv1_eq]
    exact ((hasDerivAt_sqrt_half_abs hx).comp_hasFDerivAt x hcoord_r).differentiableAt
  have hdv2 : DifferentiableAt ℝ (brockettVI 1 I I.2) x := by
    rw [hv2_eq]
    exact ((hasDerivAt_neg_sign_sqrt_half_abs hx).comp_hasFDerivAt x hcoord_r).differentiableAt
  have hbr := lieBracket_smul_vecField (hv₁ := hdv1) (hv₂ := hdv2)
    (hf₁ := (brockettFields_contDiff I.1).differentiable (by simp) x)
    (hf₂ := (brockettFields_contDiff I.2).differentiable (by simp) x)
  have hd1_fderiv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 10) ↦ Real.sqrt (|y r| / 2)) x =
      (Real.sign (x r) / (4 * Real.sqrt (|x r| / 2))) •
        (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ) := by
    exact ((hasDerivAt_sqrt_half_abs hx).comp_hasFDerivAt x hcoord_r).fderiv
  have hd2_fderiv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 10) ↦
      -Real.sign (y r) * Real.sqrt (|y r| / 2)) x =
      (-1 / (4 * Real.sqrt (|x r| / 2))) •
        (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ) := by
    exact ((hasDerivAt_neg_sign_sqrt_half_abs hx).comp_hasFDerivAt x hcoord_r).fderiv
  have hf1_eq : fderiv ℝ (brockettVI 1 I I.1) x (brockettFields I.2 x) =
      (Real.sign (x r) / (4 * Real.sqrt (|x r| / 2))) * (brockettFields I.2 x r) := by
    rw [hv1_eq, hd1_fderiv]
    simp [smul_eq_mul]
  have hf2_eq : fderiv ℝ (brockettVI 1 I I.2) x (brockettFields I.1 x) =
      (-1 / (4 * Real.sqrt (|x r| / 2))) * (brockettFields I.1 x r) := by
    rw [hv2_eq, hd2_fderiv]
    simp [smul_eq_mul]
  have hsq_pos : 0 < Real.sqrt (|x r| / 2) :=
    Real.sqrt_pos.mpr (div_pos (abs_pos.mpr hx) two_pos)
  have hsq_sq : Real.sqrt (|x r| / 2) ^ 2 = |x r| / 2 :=
    Real.sq_sqrt (div_nonneg (abs_nonneg _) two_pos.le)
  have hprod : brockettVI 1 I I.1 x * brockettVI 1 I I.2 x = -(1 / 2) * x r := by
    rw [hv1_eq, hv2_eq]
    dsimp only
    calc Real.sqrt (|x r| / 2) * (-Real.sign (x r) * Real.sqrt (|x r| / 2))
        = -Real.sign (x r) * Real.sqrt (|x r| / 2) ^ 2 := by ring
      _ = -Real.sign (x r) * (|x r| / 2) := by rw [hsq_sq]
      _ = -(1 / 2) * (Real.sign (x r) * |x r|) := by ring
      _ = -(1 / 2) * x r := by
          rcases lt_trichotomy (x r) 0 with hlt | heq | hgt
          · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
          · exact absurd heq hx
          · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
  have hc1 : brockettVI 1 I I.1 x * fderiv ℝ (brockettVI 1 I I.2) x (brockettFields I.1 x) =
      -(1 / 4) * (brockettFields I.1 x r) := by
    rw [hv1_eq, hf2_eq]
    dsimp only
    field_simp [hsq_pos.ne']
  have hc2 : brockettVI 1 I I.2 x * fderiv ℝ (brockettVI 1 I I.1) x (brockettFields I.2 x) =
      -(1 / 4) * Real.sign (x r) * Real.sign (x r) * (brockettFields I.2 x r) := by
    rw [hv2_eq, hf1_eq]
    dsimp only
    field_simp [hsq_pos.ne']
  change lieDeriv (VectorField.lieBracket ℝ
      (fun y ↦ brockettVI 1 I I.1 y • brockettFields I.1 y)
      (fun y ↦ brockettVI 1 I I.2 y • brockettFields I.2 y))
    (brockettLyapunov 1) x = _
  simp only [lieDeriv_def, hbr, brockett_lieBracket_eq hI x, map_add, map_sub, map_smul,
    smul_eq_mul, hprod, hc1, hc2]
  have hV_er : fderiv ℝ (brockettLyapunov 1) x (EuclideanSpace.single r 1) = x r := by
    rw [fderiv_brockettLyapunov_p1]
    simp
  rw [hV_er]
  ring

/-- **Exact formula for `W(x)` at `p = 1` in Section 3**: for every `x ∈ ℝ¹⁰` with
`x_4, …, x_9 ≠ 0`,
`W(x) = -(1 - (3/4) γ²)(x_0² + … + x_3²) - γ²(x_4² + … + x_9²)`. -/
theorem brockett_lyapunovMainPart_p1 (γ : ℝ) {x : EuclideanSpace ℝ (Fin 10)}
    (hx4 : x 4 ≠ 0) (hx5 : x 5 ≠ 0) (hx6 : x 6 ≠ 0)
    (hx7 : x 7 ≠ 0) (hx8 : x 8 ≠ 0) (hx9 : x 9 ≠ 0) :
    lyapunovMainPart brockettPairs brockettG0 (brockettGI 1) (brockettLyapunov 1) γ x =
      -(1 - (3 / 4) * γ ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) -
        γ ^ 2 * (x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2 + x 8 ^ 2 + x 9 ^ 2) := by
  have hsign_sq : ∀ t : ℝ, t ≠ 0 → Real.sign t ^ 2 = 1 := by
    intro t ht
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · simp [Real.sign_of_neg hlt]
    · exact absurd rfl ht
    · simp [Real.sign_of_pos hgt]
  have hLg0 : lieDeriv brockettG0 (brockettLyapunov 1) x =
      -(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
    rw [lieDeriv_def, fderiv_brockettLyapunov_p1, brockettG0_eq]
    simp [Fin.sum_univ_succ]
    ring
  have hsum : ∑ I ∈ brockettPairs,
      lieDeriv (VectorField.lieBracket ℝ (brockettGI 1 I I.1) (brockettGI 1 I I.2))
        (brockettLyapunov 1) x =
      (3 / 4) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) -
        (x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2 + x 8 ^ 2 + x 9 ^ 2) := by
    dsimp only [brockettPairs]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [brockett_pair_bracket_p1 (by decide) hx4,
      brockett_pair_bracket_p1 (by decide) hx5,
      brockett_pair_bracket_p1 (by decide) hx6,
      brockett_pair_bracket_p1 (by decide) hx7,
      brockett_pair_bracket_p1 (by decide) hx8,
      brockett_pair_bracket_p1 (by decide) hx9]
    simp [brockettTargetIdx, fderiv_brockettLyapunov_p1, sum_fin10, brockettFields, vecOf_apply]
    simp only [hsign_sq (x 4) hx4, hsign_sq (x 5) hx5, hsign_sq (x 6) hx6,
      hsign_sq (x 7) hx7, hsign_sq (x 8) hx8, hsign_sq (x 9) hx9]
    ring
  simp only [lyapunovMainPart_def, hLg0, hsum]
  ring

/-- **Sharp stability threshold for `p = 1` (repaired `(3.7)`)**: the closed-form quadratic form
`W_{p=1}(x, γ) = -(1 - (3/4) γ²)(x_0² + … + x_3²) - γ²(x_4² + … + x_9²)` is negative definite on
`ℝ¹⁰` if and only if `0 < |γ|` and `|γ| < 2 / √3`. -/
theorem brockett_p1_negDef_iff (γ : ℝ) :
    IsNegativeDefiniteOn
      (fun x : EuclideanSpace ℝ (Fin 10) ↦
        -(1 - (3 / 4) * γ ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) -
          γ ^ 2 * (x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2 + x 8 ^ 2 + x 9 ^ 2)) univ ↔
      0 < |γ| ∧ |γ| < 2 / Real.sqrt 3 := by
  constructor
  · rintro ⟨_, hneg⟩
    have he0_ne : EuclideanSpace.single (0 : Fin 10) (1 : ℝ) ≠ 0 := by
      intro h
      have := congrFun (congrArg WithLp.ofLp h) 0
      simp at this
    have he4_ne : EuclideanSpace.single (4 : Fin 10) (1 : ℝ) ≠ 0 := by
      intro h
      have := congrFun (congrArg WithLp.ofLp h) 4
      simp at this
    have h4 : -(γ ^ 2) < 0 := by
      simpa using hneg (EuclideanSpace.single 4 1) (mem_univ _) he4_ne
    have hγ_ne : γ ≠ 0 := by
      intro h0
      simp [h0] at h4
    have h0 : -(1 - (3 / 4) * γ ^ 2) < 0 := by
      simpa using hneg (EuclideanSpace.single 0 1) (mem_univ _) he0_ne
    have hγ_sq : γ ^ 2 < 4 / 3 := by linarith
    refine ⟨abs_pos.mpr hγ_ne, ?_⟩
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (|γ| * Real.sqrt 3) ^ 2 < 2 ^ 2 := by
      calc (|γ| * Real.sqrt 3) ^ 2 = γ ^ 2 * 3 := by
            rw [mul_pow, sq_abs, Real.sq_sqrt (by norm_num)]
        _ < (4 / 3) * 3 := by linarith
        _ = 2 ^ 2 := by norm_num
    nlinarith [abs_nonneg γ, Real.sqrt_nonneg 3]
  · rintro ⟨hγ_pos, hγ_lt⟩
    refine ⟨by simp, fun x _ hx0 ↦ ?_⟩
    have hγ_ne : γ ≠ 0 := abs_pos.mp hγ_pos
    have hγ_sq_pos : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ_ne
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))] at hγ_lt
    have hsq : γ ^ 2 * 3 < 4 := by
      have h1 : (|γ| * Real.sqrt 3) ^ 2 < 2 ^ 2 :=
        pow_lt_pow_left₀ hγ_lt (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) two_ne_zero
      calc γ ^ 2 * 3 = (|γ| * Real.sqrt 3) ^ 2 := by
            rw [mul_pow, sq_abs, Real.sq_sqrt (by norm_num)]
        _ < 4 := by linarith
    have hc1 : 0 < 1 - (3 / 4) * γ ^ 2 := by linarith
    set s1 := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
    set s2 := x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2 + x 8 ^ 2 + x 9 ^ 2
    have hs1_nonneg : 0 ≤ s1 := by positivity
    have hs2_nonneg : 0 ≤ s2 := by positivity
    have hsum_pos : 0 < s1 + s2 := by
      by_contra hle
      push Not at hle
      dsimp only [s1, s2] at hle
      have hq0 := sq_nonneg (x 0)
      have hq1 := sq_nonneg (x 1)
      have hq2 := sq_nonneg (x 2)
      have hq3 := sq_nonneg (x 3)
      have hq4 := sq_nonneg (x 4)
      have hq5 := sq_nonneg (x 5)
      have hq6 := sq_nonneg (x 6)
      have hq7 := sq_nonneg (x 7)
      have hq8 := sq_nonneg (x 8)
      have hq9 := sq_nonneg (x 9)
      have hs0 : x 0 ^ 2 = 0 := by linarith
      have hs1 : x 1 ^ 2 = 0 := by linarith
      have hs2 : x 2 ^ 2 = 0 := by linarith
      have hs3 : x 3 ^ 2 = 0 := by linarith
      have hs4 : x 4 ^ 2 = 0 := by linarith
      have hs5 : x 5 ^ 2 = 0 := by linarith
      have hs6 : x 6 ^ 2 = 0 := by linarith
      have hs7 : x 7 ^ 2 = 0 := by linarith
      have hs8 : x 8 ^ 2 = 0 := by linarith
      have hs9 : x 9 ^ 2 = 0 := by linarith
      have hall : ∀ j : Fin 10, x j ^ 2 = 0 := fun j ↦ by fin_cases j <;> assumption
      exact hx0 (by ext j; exact sq_eq_zero_iff.mp (hall j))
    have hmin_pos : 0 < min (1 - 3 / 4 * γ ^ 2) (γ ^ 2) := lt_min hc1 hγ_sq_pos
    have hprod : 0 < min (1 - 3 / 4 * γ ^ 2) (γ ^ 2) * (s1 + s2) := mul_pos hmin_pos hsum_pos
    have h1 : min (1 - 3 / 4 * γ ^ 2) (γ ^ 2) * s1 ≤ (1 - 3 / 4 * γ ^ 2) * s1 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hs1_nonneg
    have h2 : min (1 - 3 / 4 * γ ^ 2) (γ ^ 2) * s2 ≤ γ ^ 2 * s2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hs2_nonneg
    dsimp only
    change -(1 - 3 / 4 * γ ^ 2) * s1 - γ ^ 2 * s2 < 0
    linarith

/-- **Erratum 2 counterexample (`arXiv:2503.18006v2`, Eq. `(3.7)`)**: for `p = 1`, `γ = 5 / 4`
satisfies `0 < γ < √2`, yet at `x = (1, 0, 0, 0, 1/10, 1/10, 1/10, 1/10, 1/10, 1/10)` (where
every `x_4, …, x_9 ≠ 0`), `lyapunovMainPart` is strictly positive (`5 / 64 > 0`). -/
theorem brockett_erratum_gamma_five_fourths :
    let γ : ℝ := 5 / 4
    let x : EuclideanSpace ℝ (Fin 10) :=
      vecOf ![1, 0, 0, 0, 1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10]
    0 < γ ∧ γ < Real.sqrt 2 ∧
      0 < lyapunovMainPart brockettPairs brockettG0 (brockettGI 1) (brockettLyapunov 1) γ x := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [brockett_lyapunovMainPart_p1 (5 / 4)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    simp only [vecOf_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num

/-! ### 4. General `p > 1` Stability Condition `(3.6b)` and Exact `p = 3` Lyapunov Drift -/

/-- **Sufficient condition `(3.6b)` on `D_H = {x ∈ ℝ¹⁰ | ‖x̃‖ < H}`** (`p > 1`, `H > 0`): whenever
`0 < γ < 2 / √((2p - 1) H^{2p - 2} (1 + H))`, the upper-bound function `(3.6)` is strictly negative
at every nonzero point with `‖x̃‖ < H`. -/
theorem brockett_stabcond_m {p H γ : ℝ} (hp : 1 < p) (hH : 0 < H) (hγ : 0 < γ)
    (hγ_lt : γ < 2 / Real.sqrt ((2 * p - 1) * H ^ (2 * p - 2) * (1 + H)))
    {r1sq r2 : ℝ} (hr1 : 0 ≤ r1sq) (hr2_nonneg : 0 ≤ r2) (hr2_lt : r2 < H)
    (hne : 0 < r1sq + r2) :
    -r1sq * (1 - ((2 * p - 1) * γ ^ 2 / 4) * r2 ^ (2 * p - 2) * (1 + r2)) -
      γ ^ 2 * r2 ^ (2 * p) < 0 := by
  have h2p1 : 0 < 2 * p - 1 := by linarith
  have h2p2_nonneg : 0 ≤ 2 * p - 2 := by linarith
  have hfac_H : 0 < (2 * p - 1) * H ^ (2 * p - 2) * (1 + H) := by positivity
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr hfac_H)] at hγ_lt
  have hsq_H : γ ^ 2 * ((2 * p - 1) * H ^ (2 * p - 2) * (1 + H)) < 4 := by
    have h1 : (γ * Real.sqrt ((2 * p - 1) * H ^ (2 * p - 2) * (1 + H))) ^ 2 < 2 ^ 2 :=
      pow_lt_pow_left₀ hγ_lt (mul_nonneg hγ.le (Real.sqrt_nonneg _)) two_ne_zero
    calc γ ^ 2 * ((2 * p - 1) * H ^ (2 * p - 2) * (1 + H))
        = (γ * Real.sqrt ((2 * p - 1) * H ^ (2 * p - 2) * (1 + H))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hfac_H.le]
      _ < 4 := by linarith
  have hr2_pow_le : r2 ^ (2 * p - 2) ≤ H ^ (2 * p - 2) :=
    Real.rpow_le_rpow hr2_nonneg hr2_lt.le h2p2_nonneg
  have hmon : r2 ^ (2 * p - 2) * (1 + r2) ≤ H ^ (2 * p - 2) * (1 + H) :=
    mul_le_mul hr2_pow_le (by linarith) (by linarith) (Real.rpow_nonneg hH.le _)
  have hmon2 : (2 * p - 1) * r2 ^ (2 * p - 2) * (1 + r2) ≤
      (2 * p - 1) * H ^ (2 * p - 2) * (1 + H) := by
    have hmul := mul_le_mul_of_nonneg_left hmon h2p1.le
    linarith
  have hsq_r2 : γ ^ 2 * ((2 * p - 1) * r2 ^ (2 * p - 2) * (1 + r2)) < 4 := by
    have : γ ^ 2 * ((2 * p - 1) * r2 ^ (2 * p - 2) * (1 + r2)) ≤
        γ ^ 2 * ((2 * p - 1) * H ^ (2 * p - 2) * (1 + H)) :=
      mul_le_mul_of_nonneg_left hmon2 (sq_nonneg γ)
    linarith
  have hcoeff : 0 < 1 - ((2 * p - 1) * γ ^ 2 / 4) * r2 ^ (2 * p - 2) * (1 + r2) := by linarith
  rcases eq_or_lt_of_le hr2_nonneg with rfl | hr2_pos
  · have hr1_pos : 0 < r1sq := by linarith
    have h2p_ne : 2 * p ≠ 0 := by linarith
    have h2p2_ne : 2 * p - 2 ≠ 0 := by linarith
    simp only [Real.zero_rpow h2p_ne, Real.zero_rpow h2p2_ne, zero_mul, mul_zero, sub_zero,
      mul_one]
    linarith
  · have hterm1 : 0 ≤ r1sq * (1 - ((2 * p - 1) * γ ^ 2 / 4) * r2 ^ (2 * p - 2) * (1 + r2)) :=
      mul_nonneg hr1 hcoeff.le
    have hterm2 : 0 < γ ^ 2 * r2 ^ (2 * p) := by positivity
    linarith

/-- Helper deducing `ContDiff ℝ 2 f` from everywhere-existing first and second derivatives with
continuous second derivative. -/
private lemma contDiff_two_of_deriv2 {f f' f'' : ℝ → ℝ}
    (h1 : ∀ t, HasDerivAt f (f' t) t) (h2 : ∀ t, HasDerivAt f' (f'' t) t)
    (hc : Continuous f'') : ContDiff ℝ 2 f := by
  refine (contDiff_succ_iff_deriv (𝕜 := ℝ) (f := f) (n := (1 : ℕ∞))).mpr
    ⟨fun t ↦ (h1 t).differentiableAt, fun htop ↦ absurd htop (by decide), ?_⟩
  have hd1 : deriv f = f' := funext fun t ↦ (h1 t).deriv
  rw [hd1]
  refine (contDiff_succ_iff_deriv (𝕜 := ℝ) (f := f') (n := (0 : ℕ∞))).mpr
    ⟨fun t ↦ (h2 t).differentiableAt, fun htop ↦ absurd htop (by decide), ?_⟩
  have hd2 : deriv f' = f'' := funext fun t ↦ (h2 t).deriv
  rw [hd2]
  exact contDiff_zero.mpr hc

/-- Helper for the `t = 0` slope limit `s⁻¹ * (c * |s| ^ (e : ℝ)) → 0` when `1 < e`. -/
private lemma tendsto_slope_abs_rpow_zero {e : ℝ} (he : 1 < e) (c : ℝ) :
    Tendsto (fun s : ℝ ↦ s⁻¹ * (c * |s| ^ e)) (𝓝[≠] 0) (𝓝 0) := by
  have he1 : 0 < e - 1 := by linarith
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  set δ := min 1 ((ε / (|c| + 1)) ^ (1 / (e - 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  refine Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)) fun s hs ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_mul, abs_rpow_of_nonneg (abs_nonneg _), abs_abs]
  by_cases hs0 : s = 0
  · simp [hs0, hε]
  · have hs_pos : 0 < |s| := abs_pos.mpr hs0
    have hpow : |s|⁻¹ * (|c| * |s| ^ e) = |c| * |s| ^ (e - 1) := by
      have : e = 1 + (e - 1) := by ring
      conv_lhs => rw [this, Real.rpow_add hs_pos, Real.rpow_one]
      field_simp [hs_pos.ne']
    rw [hpow]
    have hs_lt : |s| < (ε / (|c| + 1)) ^ (1 / (e - 1)) :=
      (abs_lt.mpr ⟨hs.1, hs.2⟩).trans_le (min_le_right _ _)
    have hrpow : |s| ^ (e - 1) < ε / (|c| + 1) := by
      have h1 := Real.rpow_lt_rpow (abs_nonneg _) hs_lt he1
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel he1.ne', Real.rpow_one] at h1
    have hle : |c| * |s| ^ (e - 1) ≤ (|c| + 1) * |s| ^ (e - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
    have hlt : (|c| + 1) * |s| ^ (e - 1) < ε := by
      calc (|c| + 1) * |s| ^ (e - 1)
          < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_left hrpow (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
    exact hle.trans_lt hlt

/-- Everywhere-valid derivative of `t ↦ |t| ^ (5 / 2 : ℝ)`. -/
lemma hasDerivAt_abs_rpow_five_halves (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ (5 / 2 : ℝ))
      ((5 / 2 : ℝ) * Real.sign t * |t| ^ (3 / 2 : ℝ)) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hd := (hasDerivAt_id t).neg.rpow_const (p := (5 / 2 : ℝ)) (Or.inl (by simp [hlt.ne]))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds hlt] with s hs; simp [abs_of_neg hs]
    · simp only [Real.sign_of_neg hlt, abs_of_neg hlt]; norm_num
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simpa [smul_eq_mul] using tendsto_slope_abs_rpow_zero (by norm_num : (1 : ℝ) < 5 / 2) 1
  · have hd := (hasDerivAt_id t).rpow_const (p := (5 / 2 : ℝ)) (Or.inl hgt.ne')
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hgt] with s hs; simp [abs_of_pos hs]
    · simp only [id_eq, Real.sign_of_pos hgt, abs_of_pos hgt]; norm_num

/-- Everywhere-valid second derivative of `t ↦ |t| ^ (5 / 2 : ℝ)`. -/
lemma hasDerivAt_deriv_abs_rpow_five_halves (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (5 / 2 : ℝ) * Real.sign s * |s| ^ (3 / 2 : ℝ))
      ((15 / 4 : ℝ) * Real.sqrt |t|) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hd := ((hasDerivAt_id t).neg.rpow_const (p := (3 / 2 : ℝ))
      (Or.inl (by simp [hlt.ne]))).const_mul (-(5 / 2 : ℝ))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds hlt] with s hs; simp [Real.sign_of_neg hs, abs_of_neg hs]
    · simp only [abs_of_neg hlt, Real.sqrt_eq_rpow]; norm_num; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, Real.sqrt_zero, mul_zero]
    have ht := (tendsto_slope_abs_rpow_zero (by norm_num : (1 : ℝ) < 3 / 2) (5 / 2)).norm
    rw [norm_zero] at ht
    refine (tendsto_zero_iff_norm_tendsto_zero (E := ℝ)).mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) ht)
    simp only [zero_add, Real.sign_zero, mul_zero, zero_mul, sub_zero,
      smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2),
      abs_rpow_of_nonneg (abs_nonneg _), abs_abs]
    have hsign_le : |Real.sign s| ≤ 1 := by
      rcases lt_trichotomy s 0 with h1 | rfl | h1 <;> simp [Real.sign_of_neg, Real.sign_of_pos, *]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg s) _))
      (by positivity)
  · have hd :=
      ((hasDerivAt_id t).rpow_const (p := (3 / 2 : ℝ)) (Or.inl hgt.ne')).const_mul (5 / 2 : ℝ)
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hgt] with s hs; simp [Real.sign_of_pos hs, abs_of_pos hs]
    · simp only [id_eq, abs_of_pos hgt, Real.sqrt_eq_rpow]; norm_num; ring

/-- `t ↦ |t| ^ (5 / 2 : ℝ)` is `C²` on `ℝ` (`ContDiff ℝ 2`). -/
lemma contDiff_abs_rpow_five_halves :
    ContDiff ℝ 2 (fun t : ℝ ↦ |t| ^ (5 / 2 : ℝ)) :=
  contDiff_two_of_deriv2 hasDerivAt_abs_rpow_five_halves hasDerivAt_deriv_abs_rpow_five_halves
    (continuous_const.mul (Real.continuous_sqrt.comp continuous_abs))

/-- Everywhere-valid derivative of `t ↦ sign(t) * |t| ^ (5 / 2 : ℝ)`. -/
lemma hasDerivAt_sign_abs_rpow_five_halves (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sign s * |s| ^ (5 / 2 : ℝ))
      ((5 / 2 : ℝ) * |t| ^ (3 / 2 : ℝ)) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hd := ((hasDerivAt_id t).neg.rpow_const (p := (5 / 2 : ℝ)) (Or.inl (by simp [hlt.ne]))).neg
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds hlt] with s hs; simp [Real.sign_of_neg hs, abs_of_neg hs]
    · simp only [abs_of_neg hlt]; norm_num
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero]
    have ht := (tendsto_slope_abs_rpow_zero (by norm_num : (1 : ℝ) < 5 / 2) 1).norm
    rw [norm_zero] at ht
    refine (tendsto_zero_iff_norm_tendsto_zero (E := ℝ)).mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) ht)
    simp only [zero_add, Real.sign_zero, Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0),
      mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, one_mul,
      abs_rpow_of_nonneg (abs_nonneg _), abs_abs]
    have hsign_le : |Real.sign s| ≤ 1 := by
      rcases lt_trichotomy s 0 with h1 | rfl | h1 <;> simp [Real.sign_of_neg, Real.sign_of_pos, *]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hsign_le (Real.rpow_nonneg (abs_nonneg s) _)).trans_eq
        (one_mul _))
      (by positivity)
  · have hd := (hasDerivAt_id t).rpow_const (p := (5 / 2 : ℝ)) (Or.inl hgt.ne')
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hgt] with s hs; simp [Real.sign_of_pos hs, abs_of_pos hs]
    · simp only [id_eq, abs_of_pos hgt]; norm_num

/-- Everywhere-valid second derivative of `t ↦ sign(t) * |t| ^ (5 / 2 : ℝ)`. -/
lemma hasDerivAt_deriv_sign_abs_rpow_five_halves (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (5 / 2 : ℝ) * |s| ^ (3 / 2 : ℝ))
      ((15 / 4 : ℝ) * Real.sign t * Real.sqrt |t|) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hd := ((hasDerivAt_id t).neg.rpow_const (p := (3 / 2 : ℝ))
      (Or.inl (by simp [hlt.ne]))).const_mul (5 / 2 : ℝ)
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds hlt] with s hs; simp [abs_of_neg hs]
    · simp only [Real.sign_of_neg hlt, abs_of_neg hlt, Real.sqrt_eq_rpow]; norm_num; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simpa [smul_eq_mul] using tendsto_slope_abs_rpow_zero (by norm_num : (1 : ℝ) < 3 / 2) (5 / 2)
  · have hd :=
      ((hasDerivAt_id t).rpow_const (p := (3 / 2 : ℝ)) (Or.inl hgt.ne')).const_mul (5 / 2 : ℝ)
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hgt] with s hs; simp [abs_of_pos hs]
    · simp only [id_eq, Real.sign_of_pos hgt, abs_of_pos hgt, Real.sqrt_eq_rpow]; norm_num; ring

/-- `t ↦ sign(t) * |t| ^ (5 / 2 : ℝ)` is `C²` on `ℝ` (`ContDiff ℝ 2`). -/
lemma contDiff_sign_abs_rpow_five_halves :
    ContDiff ℝ 2 (fun t : ℝ ↦ Real.sign t * |t| ^ (5 / 2 : ℝ)) := by
  refine contDiff_two_of_deriv2 hasDerivAt_sign_abs_rpow_five_halves
    hasDerivAt_deriv_sign_abs_rpow_five_halves ?_
  have hbase : Continuous (fun s : ℝ ↦ (15 / 4 : ℝ) * Real.sqrt |s|) :=
    continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)
  rw [Metric.continuous_iff]
  intro t ε hε
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp hbase t ε hε
    refine ⟨min δ (-t), lt_min hδ (neg_pos.mpr hlt), fun s hs ↦ ?_⟩
    rw [Real.dist_eq] at hs
    have hs_neg : s < 0 := by linarith [(abs_lt.mp hs).2, min_le_right δ (-t)]
    have hdist : dist s t < δ := by
      rw [Real.dist_eq]
      exact abs_lt.mpr ⟨neg_lt.mp ((neg_lt.mp (abs_lt.mp hs).1).trans_le (min_le_left δ (-t))),
        (abs_lt.mp hs).2.trans_le (min_le_left δ (-t))⟩
    simpa [Real.sign_of_neg hs_neg, Real.sign_of_neg hlt] using hcont s hdist
  · refine ⟨(4 / 15 * ε) ^ 2, by positivity, fun s hs ↦ ?_⟩
    rw [Real.dist_eq, abs_zero, Real.sqrt_zero, mul_zero, sub_zero, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 15 / 4), abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsign_le : |Real.sign s| ≤ 1 := by
      rcases lt_trichotomy s 0 with h1 | rfl | h1 <;> simp [Real.sign_of_neg, Real.sign_of_pos, *]
    have hsqrt : Real.sqrt |s| < 4 / 15 * ε := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 / 15 * ε)]
      exact Real.sqrt_lt_sqrt (abs_nonneg _) (by simpa [Real.dist_eq] using hs)
    nlinarith [Real.sqrt_nonneg |s|]
  · obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp hbase t ε hε
    refine ⟨min δ t, lt_min hδ hgt, fun s hs ↦ ?_⟩
    rw [Real.dist_eq] at hs
    have hs_pos : 0 < s := by linarith [(abs_lt.mp hs).1, min_le_right δ t]
    have hdist : dist s t < δ := by
      rw [Real.dist_eq]
      exact abs_lt.mpr ⟨neg_lt.mp ((neg_lt.mp (abs_lt.mp hs).1).trans_le (min_le_left δ t)),
        (abs_lt.mp hs).2.trans_le (min_le_left δ t)⟩
    simpa [Real.sign_of_pos hs_pos, Real.sign_of_pos hgt] using hcont s hdist

/-- Derivative of `brockettLyapunov 3` at `x` applied to `v`. -/
lemma fderiv_brockettLyapunov_p3 (x v : EuclideanSpace ℝ (Fin 10)) :
    fderiv ℝ (brockettLyapunov 3) x v =
      x 0 * v 0 + x 1 * v 1 + x 2 * v 2 + x 3 * v 3 +
        x 4 ^ 5 * v 4 + x 5 ^ 5 * v 5 + x 6 ^ 5 * v 6 +
        x 7 ^ 5 * v 7 + x 8 ^ 5 * v 8 + x 9 ^ 5 * v 9 := by
  have hp2 : ∀ j : Fin 10, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 10) ↦ (EuclideanSpace.proj j) y ^ 2)
      ((2 * x j) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ)) x := fun j ↦ by
    simpa [Nat.cast_ofNat, mul_comm] using
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
  have hp6 : ∀ j : Fin 10, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 10) ↦ (EuclideanSpace.proj j) y ^ 6)
      ((6 * x j ^ 5) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ)) x := fun j ↦ by
    simpa [Nat.cast_ofNat, mul_comm] using
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 6
  have hd := (((((hp2 0).add (hp2 1)).add ((hp2 2).add (hp2 3))).const_mul (1 / 2 : ℝ)).add
    ((((((hp6 4).add (hp6 5)).add ((hp6 6).add (hp6 7))).add
      ((hp6 8).add (hp6 9))).const_mul (1 / 6 : ℝ))))
  have hd' : HasFDerivAt (brockettLyapunov 3) _ x :=
    hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp only [brockettLyapunov, Pi.add_apply]
      norm_num
      have h6 : ∀ t : ℝ, |t| ^ 6 = t ^ 6 := fun t ↦ Even.pow_abs (by decide) t
      simp only [h6]
      change (1 / 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) +
          (1 / 6) * (y 4 ^ 6 + y 5 ^ 6 + y 6 ^ 6 + y 7 ^ 6 + y 8 ^ 6 + y 9 ^ 6) =
        (1 / 2) * ((y 0 ^ 2 + y 1 ^ 2) + (y 2 ^ 2 + y 3 ^ 2)) +
          (1 / 6) * (((y 4 ^ 6 + y 5 ^ 6) + (y 6 ^ 6 + y 7 ^ 6)) + (y 8 ^ 6 + y 9 ^ 6))
      ring)
  rw [hd'.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change (1 / 2) * ((2 * x 0 * v 0 + 2 * x 1 * v 1) + (2 * x 2 * v 2 + 2 * x 3 * v 3)) +
      (1 / 6) * (((6 * x 4 ^ 5 * v 4 + 6 * x 5 ^ 5 * v 5) +
        (6 * x 6 ^ 5 * v 6 + 6 * x 7 ^ 5 * v 7)) +
        (6 * x 8 ^ 5 * v 8 + 6 * x 9 ^ 5 * v 9)) = _
  ring

private lemma abs_neg_half_sign_rpow5 (t : ℝ) :
    |-(1 / 2) * Real.sign t * |t| ^ (5 : ℝ)| = (1 / 2) * |t| ^ (5 : ℝ) := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_neg, abs_one, mul_one,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  · simp [Real.zero_rpow (by norm_num : (5 : ℝ) ≠ 0)]
  · rw [Real.sign_of_pos hgt, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_one, mul_one,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]

/-- Simplified formula for `brockettVI 3 I I.1`. -/
lemma brockettVI_p3_fst {I : Fin 4 × Fin 4} (hI : I ∈ brockettPairs) :
    brockettVI 3 I I.1 =
      fun x : EuclideanSpace ℝ (Fin 10) ↦
        (1 / Real.sqrt 2) * |x (brockettTargetIdx I)| ^ (5 / 2 : ℝ) := by
  ext x
  simp only [brockettVI, hI, ↓reduceIte, brockettVTilde]
  rw [show (2 * (3 : ℝ) - 1) = 5 by norm_num, abs_neg_half_sign_rpow5,
    Real.sqrt_mul (by norm_num), Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_eq_rpow (|x (brockettTargetIdx I)| ^ (5 : ℝ)), ← Real.rpow_mul (abs_nonneg _)]
  norm_num

/-- Simplified formula for `brockettVI 3 I I.2`. -/
lemma brockettVI_p3_snd {I : Fin 4 × Fin 4} (hI : I ∈ brockettPairs) :
    brockettVI 3 I I.2 =
      fun x : EuclideanSpace ℝ (Fin 10) ↦
        -(1 / Real.sqrt 2) * (Real.sign (x (brockettTargetIdx I)) *
          |x (brockettTargetIdx I)| ^ (5 / 2 : ℝ)) := by
  have hne : I.1 ≠ I.2 := by
    simp only [brockettPairs, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  ext x
  simp only [brockettVI, hI, ↓reduceIte, Ne.symm hne, brockettVTilde]
  set t := x (brockettTargetIdx I)
  have hsign : Real.sign (-(1 / 2) * Real.sign t * |t| ^ (5 : ℝ)) = -Real.sign t := by
    rcases lt_trichotomy t 0 with hlt | heq | hgt
    · have hp5 : 0 < |t| ^ (5 : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr hlt.ne) 5
      rw [Real.sign_of_neg hlt, Real.sign_of_pos (by nlinarith)]; norm_num
    · simp [heq, Real.zero_rpow (by norm_num : (5 : ℝ) ≠ 0)]
    · have hp5 : 0 < |t| ^ (5 : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr hgt.ne') 5
      rw [Real.sign_of_pos hgt, Real.sign_of_neg (by nlinarith)]
  rw [show (2 * (3 : ℝ) - 1) = 5 by norm_num, abs_neg_half_sign_rpow5, hsign,
    Real.sqrt_mul (by norm_num), Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_eq_rpow (|t| ^ (5 : ℝ)), ← Real.rpow_mul (abs_nonneg _)]
  norm_num; ring

/-- Single-pair bracket contribution `L_{[g_i^I, g_j^I]} V(x)` for `p = 3` everywhere on `ℝ¹⁰`. -/
lemma brockett_pair_bracket_p3 {I : Fin 4 × Fin 4} (hI : I ∈ brockettPairs)
    (x : EuclideanSpace ℝ (Fin 10)) :
    lieDeriv (VectorField.lieBracket ℝ (brockettGI 3 I I.1) (brockettGI 3 I I.2))
      (brockettLyapunov 3) x =
      -x (brockettTargetIdx I) ^ 10 -
        (5 / 4) * x (brockettTargetIdx I) ^ 4 *
          (fderiv ℝ (brockettLyapunov 3) x (brockettFields I.2 x) *
            (brockettFields I.1 x (brockettTargetIdx I)) -
           fderiv ℝ (brockettLyapunov 3) x (brockettFields I.1 x) *
            (brockettFields I.2 x (brockettTargetIdx I))) := by
  set r := brockettTargetIdx I
  have hv1_eq := brockettVI_p3_fst hI
  have hv2_eq := brockettVI_p3_snd hI
  have hcoord_r : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 10) ↦ y r)
      (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ).hasFDerivAt
  have hd1 : HasFDerivAt (brockettVI 3 I I.1)
      ((1 / Real.sqrt 2 : ℝ) • (((5 / 2 : ℝ) * Real.sign (x r) * |x r| ^ (3 / 2 : ℝ)) •
        (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ))) x := by
    rw [hv1_eq]
    exact ((hasDerivAt_abs_rpow_five_halves (x r)).comp_hasFDerivAt x hcoord_r).const_mul _
  have hd2 : HasFDerivAt (brockettVI 3 I I.2)
      ((-(1 / Real.sqrt 2 : ℝ)) • (((5 / 2 : ℝ) * |x r| ^ (3 / 2 : ℝ)) •
        (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ))) x := by
    rw [hv2_eq]
    exact ((hasDerivAt_sign_abs_rpow_five_halves (x r)).comp_hasFDerivAt x hcoord_r).const_mul _
  have hbr := lieBracket_smul_vecField hd1.differentiableAt hd2.differentiableAt
    ((brockettFields_contDiff I.1).differentiable (by simp) x)
    ((brockettFields_contDiff I.2).differentiable (by simp) x)
  have hf1_eq : fderiv ℝ (brockettVI 3 I I.1) x (brockettFields I.2 x) =
      (1 / Real.sqrt 2) * ((5 / 2) * Real.sign (x r) * |x r| ^ (3 / 2 : ℝ)) *
        (brockettFields I.2 x r) := by
    rw [hd1.fderiv]
    simp only [smul_apply, smul_eq_mul]; change (1 / Real.sqrt 2) * ((5 / 2) * Real.sign (x r) *
      |x r| ^ (3 / 2 : ℝ) * (brockettFields I.2 x r)) = _; ring
  have hf2_eq : fderiv ℝ (brockettVI 3 I I.2) x (brockettFields I.1 x) =
      -(1 / Real.sqrt 2) * ((5 / 2) * |x r| ^ (3 / 2 : ℝ)) * (brockettFields I.1 x r) := by
    rw [hd2.fderiv]
    simp only [smul_apply, smul_eq_mul]; change -(1 / Real.sqrt 2) * ((5 / 2) *
      |x r| ^ (3 / 2 : ℝ) * (brockettFields I.1 x r)) = _; ring
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hpow5 : |x r| ^ (5 / 2 : ℝ) * |x r| ^ (5 / 2 : ℝ) = |x r| ^ (5 : ℕ) := by
    rw [← Real.rpow_add' (abs_nonneg _) (by norm_num : (5 / 2 : ℝ) + 5 / 2 ≠ 0),
      show (5 / 2 : ℝ) + 5 / 2 = (5 : ℕ) by norm_num, Real.rpow_natCast]
  have hpow4 : |x r| ^ (5 / 2 : ℝ) * |x r| ^ (3 / 2 : ℝ) = x r ^ 4 := by
    rw [← Real.rpow_add' (abs_nonneg _) (by norm_num : (5 / 2 : ℝ) + 3 / 2 ≠ 0),
      show (5 / 2 : ℝ) + 3 / 2 = (4 : ℕ) by norm_num, Real.rpow_natCast]
    exact Even.pow_abs (by decide) (x r)
  have hsign5 : Real.sign (x r) * |x r| ^ (5 : ℕ) = x r ^ 5 := by
    rcases lt_trichotomy (x r) 0 with hlt | heq | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · simp [heq]
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
  have hsign_sq4 : Real.sign (x r) ^ 2 * x r ^ 4 = x r ^ 4 := by
    rcases lt_trichotomy (x r) 0 with hlt | heq | hgt <;>
      simp [Real.sign_of_neg, Real.sign_of_pos, *]
  have hprod : brockettVI 3 I I.1 x * brockettVI 3 I I.2 x = -(1 / 2) * x r ^ 5 := by
    rw [hv1_eq, hv2_eq]; dsimp only
    calc ((1 / Real.sqrt 2) * |x r| ^ (5 / 2 : ℝ)) *
          (-(1 / Real.sqrt 2) * (Real.sign (x r) * |x r| ^ (5 / 2 : ℝ)))
        = -(1 / Real.sqrt 2 ^ 2) * (Real.sign (x r) *
            (|x r| ^ (5 / 2 : ℝ) * |x r| ^ (5 / 2 : ℝ))) := by ring
      _ = -(1 / 2) * x r ^ 5 := by rw [hsq2, hpow5, hsign5]
  have hc1 : brockettVI 3 I I.1 x * fderiv ℝ (brockettVI 3 I I.2) x (brockettFields I.1 x) =
      -(5 / 4) * x r ^ 4 * (brockettFields I.1 x r) := by
    rw [hv1_eq, hf2_eq]; dsimp only
    calc ((1 / Real.sqrt 2) * |x r| ^ (5 / 2 : ℝ)) *
          (-(1 / Real.sqrt 2) * ((5 / 2) * |x r| ^ (3 / 2 : ℝ)) * (brockettFields I.1 x r))
        = -(5 / 4) * (1 / (Real.sqrt 2 ^ 2 / 2)) *
            (|x r| ^ (5 / 2 : ℝ) * |x r| ^ (3 / 2 : ℝ)) * (brockettFields I.1 x r) := by ring
      _ = -(5 / 4) * x r ^ 4 * (brockettFields I.1 x r) := by rw [hsq2, hpow4]; ring
  have hc2 : brockettVI 3 I I.2 x * fderiv ℝ (brockettVI 3 I I.1) x (brockettFields I.2 x) =
      -(5 / 4) * x r ^ 4 * (brockettFields I.2 x r) := by
    rw [hv2_eq, hf1_eq]; dsimp only
    calc (-(1 / Real.sqrt 2) * (Real.sign (x r) * |x r| ^ (5 / 2 : ℝ))) *
          ((1 / Real.sqrt 2) * ((5 / 2) * Real.sign (x r) * |x r| ^ (3 / 2 : ℝ)) *
            (brockettFields I.2 x r))
        = -(5 / 4) * (1 / (Real.sqrt 2 ^ 2 / 2)) *
            (Real.sign (x r) ^ 2 * (|x r| ^ (5 / 2 : ℝ) * |x r| ^ (3 / 2 : ℝ))) *
              (brockettFields I.2 x r) := by ring
      _ = -(5 / 4) * x r ^ 4 * (brockettFields I.2 x r) := by rw [hsq2, hpow4, hsign_sq4]; ring
  change lieDeriv (VectorField.lieBracket ℝ
      (fun y ↦ brockettVI 3 I I.1 y • brockettFields I.1 y)
      (fun y ↦ brockettVI 3 I I.2 y • brockettFields I.2 y))
    (brockettLyapunov 3) x = _
  simp only [lieDeriv_def, hbr, brockett_lieBracket_eq hI x, map_add, map_sub, map_smul,
    smul_eq_mul, hprod, hc1, hc2]
  have hV_er : fderiv ℝ (brockettLyapunov 3) x (EuclideanSpace.single r 1) = x r ^ 5 := by
    rw [fderiv_brockettLyapunov_p3]
    simp only [brockettPairs, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [r, brockettTargetIdx]
  rw [hV_er]
  ring

/-- **Lyapunov drift upper bound `(3.6)` at `p = 3` on `Metric.ball 0 1`**: for every
`x ∈ Metric.ball 0 1` and `γ ∈ ℝ`,
`W(x) ≤ -(1 - 60 γ²)(x_0² + x_1² + x_2² + x_3²) - γ²(x_4¹⁰ + … + x_9¹⁰)`. -/
theorem brockett_lyapunovMainPart_p3_ball_bound (γ : ℝ)
    {x : EuclideanSpace ℝ (Fin 10)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 10)) 1) :
    lyapunovMainPart brockettPairs brockettG0 (brockettGI 3) (brockettLyapunov 3) γ x ≤
      -(1 - 60 * γ ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) -
        γ ^ 2 * (x 4 ^ 10 + x 5 ^ 10 + x 6 ^ 10 + x 7 ^ 10 + x 8 ^ 10 + x 9 ^ 10) := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hcoord_le : ∀ j : Fin 10, |x j| ≤ 1 := fun j ↦ (PiLp.norm_apply_le x j).trans hx.le
  have hp4 : ∀ j : Fin 10, x j ^ 4 ≤ 1 := fun j ↦ by
    have h1 : |x j| ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (hcoord_le j) 4
    rwa [Even.pow_abs (by decide), one_pow] at h1
  have hp5 : ∀ j : Fin 10, |x j ^ 5| ≤ 1 := fun j ↦ by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hcoord_le j) 5).trans_eq (one_pow 5)
  have h4_nonneg : ∀ j : Fin 10, 0 ≤ x j ^ 4 := fun j ↦ Even.pow_nonneg (by decide) _
  set S1 := |x 0| + |x 1| + |x 2| + |x 3|
  have hS1_nonneg : 0 ≤ S1 := by dsimp only [S1]; positivity
  have hS1_sq : S1 ^ 2 ≤ 4 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
    dsimp only [S1]
    nlinarith [sq_nonneg (|x 0| - |x 1|), sq_nonneg (|x 0| - |x 2|), sq_nonneg (|x 0| - |x 3|),
      sq_nonneg (|x 1| - |x 2|), sq_nonneg (|x 1| - |x 3|), sq_nonneg (|x 2| - |x 3|),
      sq_abs (x 0), sq_abs (x 1), sq_abs (x 2), sq_abs (x 3)]
  have habs4 : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
  have hLf : ∀ k : Fin 4, |fderiv ℝ (brockettLyapunov 3) x (brockettFields k x)| ≤ S1 := by
    intro k
    rw [fderiv_brockettLyapunov_p3]
    fin_cases k
    · suffices |x 0 + -(x 4 ^ 5 * x 1) + -(x 5 ^ 5 * x 2) + -(x 6 ^ 5 * x 3)| ≤ S1 by
        simpa [brockettFields, vecOf_apply]
      have := habs4 (x 0) (-(x 4 ^ 5 * x 1)) (-(x 5 ^ 5 * x 2)) (-(x 6 ^ 5 * x 3))
      rw [abs_neg, abs_mul, abs_neg, abs_mul, abs_neg, abs_mul] at this
      have := hp5 4; have := hp5 5; have := hp5 6; dsimp only [S1]
      nlinarith [abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]
    · suffices |x 1 + x 4 ^ 5 * x 0 + -(x 7 ^ 5 * x 2) + -(x 8 ^ 5 * x 3)| ≤ S1 by
        simpa [brockettFields, vecOf_apply]
      have := habs4 (x 1) (x 4 ^ 5 * x 0) (-(x 7 ^ 5 * x 2)) (-(x 8 ^ 5 * x 3))
      rw [abs_mul, abs_neg, abs_mul, abs_neg, abs_mul] at this
      have := hp5 4; have := hp5 7; have := hp5 8; dsimp only [S1]
      nlinarith [abs_nonneg (x 0), abs_nonneg (x 2), abs_nonneg (x 3)]
    · suffices |x 2 + x 5 ^ 5 * x 0 + x 7 ^ 5 * x 1 + -(x 9 ^ 5 * x 3)| ≤ S1 by
        simpa [brockettFields, vecOf_apply]
      have := habs4 (x 2) (x 5 ^ 5 * x 0) (x 7 ^ 5 * x 1) (-(x 9 ^ 5 * x 3))
      rw [abs_mul, abs_mul, abs_neg, abs_mul] at this
      have := hp5 5; have := hp5 7; have := hp5 9; dsimp only [S1]
      nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 3)]
    · suffices |x 3 + x 6 ^ 5 * x 0 + x 8 ^ 5 * x 1 + x 9 ^ 5 * x 2| ≤ S1 by
        simpa [brockettFields, vecOf_apply]
      have := habs4 (x 3) (x 6 ^ 5 * x 0) (x 8 ^ 5 * x 1) (x 9 ^ 5 * x 2)
      rw [abs_mul, abs_mul, abs_mul] at this
      have := hp5 6; have := hp5 8; have := hp5 9; dsimp only [S1]
      nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]
  have hfr : ∀ I ∈ brockettPairs, ∀ k : Fin 4,
      |brockettFields k x (brockettTargetIdx I)| ≤ S1 := by
    intro I hI k
    simp only [brockettPairs, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases k <;>
      simp [brockettTargetIdx, brockettFields, vecOf_apply, S1] <;>
      linarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]
  have hpair_le : ∀ I ∈ brockettPairs,
      lieDeriv (VectorField.lieBracket ℝ (brockettGI 3 I I.1) (brockettGI 3 I I.2))
        (brockettLyapunov 3) x ≤
      -x (brockettTargetIdx I) ^ 10 + 10 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
    intro I hI
    rw [brockett_pair_bracket_p3 hI x]
    set r := brockettTargetIdx I
    have hdiff :
        |fderiv ℝ (brockettLyapunov 3) x (brockettFields I.2 x) * (brockettFields I.1 x r) -
          fderiv ℝ (brockettLyapunov 3) x (brockettFields I.1 x) * (brockettFields I.2 x r)| ≤
        2 * S1 ^ 2 := by
      calc _ ≤ |fderiv ℝ (brockettLyapunov 3) x (brockettFields I.2 x)| * |brockettFields I.1 x r| +
              |fderiv ℝ (brockettLyapunov 3) x (brockettFields I.1 x)| * |brockettFields I.2 x r| :=
            (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ S1 * S1 + S1 * S1 :=
            add_le_add
              (mul_le_mul (hLf I.2) (hfr I hI I.1) (abs_nonneg _) hS1_nonneg)
              (mul_le_mul (hLf I.1) (hfr I hI I.2) (abs_nonneg _) hS1_nonneg)
        _ = 2 * S1 ^ 2 := by ring
    have hterm :
        -(5 / 4) * x r ^ 4 *
          (fderiv ℝ (brockettLyapunov 3) x (brockettFields I.2 x) * (brockettFields I.1 x r) -
           fderiv ℝ (brockettLyapunov 3) x (brockettFields I.1 x) * (brockettFields I.2 x r)) ≤
        10 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
      have habs := le_abs_self (-(5 / 4) * x r ^ 4 *
        (fderiv ℝ (brockettLyapunov 3) x (brockettFields I.2 x) * (brockettFields I.1 x r) -
         fderiv ℝ (brockettLyapunov 3) x (brockettFields I.1 x) * (brockettFields I.2 x r)))
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4),
        abs_of_nonneg (h4_nonneg r)] at habs
      have h1 : -(5 / 4) * x r ^ 4 *
          (fderiv ℝ (brockettLyapunov 3) x (brockettFields I.2 x) * (brockettFields I.1 x r) -
           fderiv ℝ (brockettLyapunov 3) x (brockettFields I.1 x) * (brockettFields I.2 x r)) ≤
          (5 / 4) * x r ^ 4 * (2 * S1 ^ 2) :=
        habs.trans (mul_le_mul_of_nonneg_left hdiff (by positivity))
      have hr4 := hp4 r
      have hS1_nonneg2 : 0 ≤ 2 * S1 ^ 2 := by positivity
      nlinarith [h4_nonneg r]
    linarith
  have hLg0 : lieDeriv brockettG0 (brockettLyapunov 3) x =
      -(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
    rw [lieDeriv_def, fderiv_brockettLyapunov_p3, brockettG0_eq]
    simp [vecOf_apply]; ring
  have hsum_le : ∑ I ∈ brockettPairs,
      lieDeriv (VectorField.lieBracket ℝ (brockettGI 3 I I.1) (brockettGI 3 I I.2))
        (brockettLyapunov 3) x ≤
      60 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) -
        (x 4 ^ 10 + x 5 ^ 10 + x 6 ^ 10 + x 7 ^ 10 + x 8 ^ 10 + x 9 ^ 10) := by
    have hsum6 : ∑ I ∈ brockettPairs,
        (-x (brockettTargetIdx I) ^ 10 + 10 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) =
        60 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) -
          (x 4 ^ 10 + x 5 ^ 10 + x 6 ^ 10 + x 7 ^ 10 + x 8 ^ 10 + x 9 ^ 10) := by
      dsimp only [brockettPairs]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [brockettTargetIdx]; ring
    exact (Finset.sum_le_sum hpair_le).trans_eq hsum6
  rw [lyapunovMainPart_def, hLg0]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg γ)
  linarith

lemma eq_zero_of_quad_even_pow_eq_zero (k : ℕ) (hk : Even k)
    {x : EuclideanSpace ℝ (Fin 10)}
    (h4 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 0)
    (hk_sum : x 4 ^ k + x 5 ^ k + x 6 ^ k + x 7 ^ k + x 8 ^ k + x 9 ^ k = 0) : x = 0 := by
  have hq0 := sq_nonneg (x 0); have hq1 := sq_nonneg (x 1)
  have hq2 := sq_nonneg (x 2); have hq3 := sq_nonneg (x 3)
  have hp4 : 0 ≤ x 4 ^ k := hk.pow_nonneg _; have hp5 : 0 ≤ x 5 ^ k := hk.pow_nonneg _
  have hp6 : 0 ≤ x 6 ^ k := hk.pow_nonneg _; have hp7 : 0 ≤ x 7 ^ k := hk.pow_nonneg _
  have hp8 : 0 ≤ x 8 ^ k := hk.pow_nonneg _; have hp9 : 0 ≤ x 9 ^ k := hk.pow_nonneg _
  have hx0_0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hx0_1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hx0_2 : x 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hx0_3 : x 3 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hx0_4 : x 4 = 0 := eq_zero_of_pow_eq_zero (n := k) (by linarith)
  have hx0_5 : x 5 = 0 := eq_zero_of_pow_eq_zero (n := k) (by linarith)
  have hx0_6 : x 6 = 0 := eq_zero_of_pow_eq_zero (n := k) (by linarith)
  have hx0_7 : x 7 = 0 := eq_zero_of_pow_eq_zero (n := k) (by linarith)
  have hx0_8 : x 8 = 0 := eq_zero_of_pow_eq_zero (n := k) (by linarith)
  have hx0_9 : x 9 = 0 := eq_zero_of_pow_eq_zero (n := k) (by linarith)
  ext j; fin_cases j <;> assumption

/-- **Negative definiteness of `W(x)` at `p = 3` on `Metric.ball 0 1`**: for every `γ` with
`0 < |γ| < 1 / √60`, `lyapunovMainPart` at `p = 3` is negative definite on `Metric.ball 0 1`. -/
theorem brockett_p3_negDef_ball {γ : ℝ} (hγ : 0 < |γ|)
    (hγ_lt : |γ| < 1 / Real.sqrt 60) :
    IsNegativeDefiniteOn
      (lyapunovMainPart brockettPairs brockettG0 (brockettGI 3) (brockettLyapunov 3) γ)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 10)) 1) := by
  have hγ_sq_pos : 0 < γ ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hγ)
  have hγ_sq_lt : 60 * γ ^ 2 < 1 := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))] at hγ_lt
    have hsq : (|γ| * Real.sqrt 60) ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ hγ_lt (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) two_ne_zero
    rw [mul_pow, sq_abs, Real.sq_sqrt (by norm_num), one_pow] at hsq
    linarith
  refine ⟨?_, fun x hx hx0 ↦ ?_⟩
  · have hle := brockett_lyapunovMainPart_p3_ball_bound γ
      (Metric.mem_ball_self zero_lt_one : (0 : EuclideanSpace ℝ (Fin 10)) ∈ Metric.ball 0 1)
    have hge : 0 ≤ lyapunovMainPart brockettPairs brockettG0 (brockettGI 3)
        (brockettLyapunov 3) γ 0 := by
      rw [lyapunovMainPart_def, Finset.sum_eq_zero fun I hI ↦ by simp [brockett_pair_bracket_p3 hI]]
      simp only [lieDeriv_def, brockettG0_eq, fderiv_brockettLyapunov_p3]
      simp
    simp at hle
    linarith
  · have hW_le := brockett_lyapunovMainPart_p3_ball_bound γ hx
    have h10_nonneg : ∀ j : Fin 10, 0 ≤ x j ^ 10 := fun j ↦ Even.pow_nonneg (by decide) _
    have hsum10_nonneg : 0 ≤ x 4 ^ 10 + x 5 ^ 10 + x 6 ^ 10 + x 7 ^ 10 + x 8 ^ 10 + x 9 ^ 10 := by
      linarith [h10_nonneg 4, h10_nonneg 5, h10_nonneg 6, h10_nonneg 7, h10_nonneg 8, h10_nonneg 9]
    have hsum4_nonneg : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
      linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    by_contra hge
    push Not at hge
    have hpart1 : (1 - 60 * γ ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) = 0 := by nlinarith
    have hpart2 :
        γ ^ 2 * (x 4 ^ 10 + x 5 ^ 10 + x 6 ^ 10 + x 7 ^ 10 + x 8 ^ 10 + x 9 ^ 10) = 0 := by
      nlinarith
    exact hx0 (eq_zero_of_quad_even_pow_eq_zero 10 (by decide)
      ((mul_eq_zero.mp hpart1).resolve_left (by linarith))
      ((mul_eq_zero.mp hpart2).resolve_left hγ_sq_pos.ne'))

/-! ### 5. `C²` Regularity at `p = 3` and Erratum 3 Counterexample (`classical-preprint.tex:587`) -/

/-- The closed-loop drift `brockettG0` is smooth (`ContDiff ℝ ⊤`). -/
lemma brockettG0_contDiff : ContDiff ℝ ⊤ brockettG0 := by
  have hp : ∀ i : Fin 10, ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 10) ↦ x i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ).contDiff
  have hg0_eq : brockettG0 = fun x ↦ ∑ k : Fin 4, (-x (k.castAdd 6)) • brockettFields k x := by
    ext x i; simp [brockettG0, closedLoopDrift_def, brockettV0]
  rw [hg0_eq]
  exact ContDiff.sum fun k _ ↦ (hp (k.castAdd 6)).neg.smul (brockettFields_contDiff k)

/-- Each feedback amplitude `brockettVI 3 I k` is `C²` on `ℝ¹⁰`. -/
lemma brockettVI_p3_contDiff {I : Fin 4 × Fin 4} (hI : I ∈ brockettPairs) (k : Fin 4) :
    ContDiff ℝ 2 (brockettVI 3 I k) := by
  have hp : ∀ i : Fin 10, ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 10) ↦ x i) := fun i ↦
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ).contDiff).of_le le_top
  have hv_ite : brockettVI 3 I k = fun x ↦
      if k = I.1 then Real.sqrt |brockettVTilde 3 I x|
      else if k = I.2 then Real.sqrt |brockettVTilde 3 I x| * Real.sign (brockettVTilde 3 I x)
      else 0 := funext fun x ↦ by simp [brockettVI, hI]
  rw [hv_ite]
  split_ifs
  · rw [show (fun x : EuclideanSpace ℝ (Fin 10) ↦ Real.sqrt |brockettVTilde 3 I x|) =
        brockettVI 3 I I.1 from funext fun x ↦ by simp [brockettVI, hI],
      brockettVI_p3_fst hI]
    exact contDiff_const.mul (contDiff_abs_rpow_five_halves.comp (hp (brockettTargetIdx I)))
  · have hne : I.1 ≠ I.2 := by
      simp only [brockettPairs, Finset.mem_insert, Finset.mem_singleton] at hI
      rcases hI with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [show (fun x : EuclideanSpace ℝ (Fin 10) ↦
        Real.sqrt |brockettVTilde 3 I x| * Real.sign (brockettVTilde 3 I x)) =
        brockettVI 3 I I.2 from funext fun x ↦ by simp [brockettVI, hI, Ne.symm hne],
      brockettVI_p3_snd hI]
    exact contDiff_const.mul (contDiff_sign_abs_rpow_five_halves.comp (hp (brockettTargetIdx I)))
  · exact contDiff_const

/-- Each oscillatory vector field `brockettGI 3 I k` is `C²` on `ℝ¹⁰`. -/
lemma brockettGI_p3_contDiff {I : Fin 4 × Fin 4} (hI : I ∈ brockettPairs) (k : Fin 4) :
    ContDiff ℝ 2 (brockettGI 3 I k) :=
  (brockettVI_p3_contDiff hI k).smul ((brockettFields_contDiff k).of_le le_top)

lemma brockettG0_zero : brockettG0 0 = 0 := by
  ext i; fin_cases i <;> simp [brockettG0_eq]

lemma brockettGI_p3_zero (I : Fin 4 × Fin 4) (k : Fin 4) : brockettGI 3 I k 0 = 0 := by
  simp [brockettGI, closedLoopOscField_def, brockettVI, brockettVTilde]

lemma brockettGI_p3_supp {I : Fin 4 × Fin 4} (hI : I ∈ brockettPairs) {k : Fin 4}
    (hk1 : k ≠ I.1) (hk2 : k ≠ I.2) : brockettGI 3 I k = 0 := by
  ext x i
  simp [brockettGI, closedLoopOscField_def, brockettVI, hI, hk1, hk2]

/-! ### 6. Erratum 1 Counterexample: Missing `1/2` Factor in `(2.13)` -/

/-- **Erratum 1 counterexample (`arXiv:2503.18006v2`, Theorem 2, Eq. `(2.13)`)**: on the 3-state,
2-input Heisenberg integrator `f_0(x) = (1, 0, -x_1)^⊤`, `f_1(x) = (0, 1, x_0)^⊤` with
`[f_0, f_1](x) = 2 e_2` and `V(x) = (1/2)(x_0² + x_1² + x_2²)`, `inverseControlBracket_identity`
`(2.14)` holds with the `1/2` factor in `inverseFeedbackCorrection` (giving
`DV(x_0)(Φ(x_0, 1)) = 1/4`), whereas omitting the `1/2` factor yields `1/2 ≠ 1/4` at
`x_0 = (1, 0, 1)^⊤`, `γ = 1`. -/
theorem erratum_theorem2_half_factor :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun k x ↦
      match k with | 0 => vecOf ![1, 0, -x 1] | 1 => vecOf ![0, 1, x 0]
    let S : Finset (Fin 2 × Fin 2) := {(0, 1)}
    let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
    let vTilde : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ x ↦ -(1 / 2) * x 2
    let x₀ : EuclideanSpace ℝ (Fin 3) := vecOf ![1, 0, 1]
    fderiv ℝ V x₀ (inverseFeedbackCorrection S f vTilde 1 x₀) = 1 / 4 ∧
      fderiv ℝ V x₀ (Real.sign (vTilde (0, 1) x₀) •
        (fderiv ℝ (fun y ↦ |vTilde (0, 1) y|) x₀ (f 0 x₀) • f 1 x₀ -
         fderiv ℝ (fun y ↦ |vTilde (0, 1) y|) x₀ (f 1 x₀) • f 0 x₀)) = 1 / 2 := by
  dsimp only
  set x₀ : EuclideanSpace ℝ (Fin 3) := vecOf ![1, 0, 1]
  have hd_abs : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ |-(1 / 2) * y 2|) x₀ =
      (1 / 2 : ℝ) • (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := by
    have hpos : 0 < x₀ 2 := by simp [x₀]
    have hev : (fun y : EuclideanSpace ℝ (Fin 3) ↦ |-(1 / 2) * y 2|) =ᶠ[𝓝 x₀]
        fun y ↦ (1 / 2) * y 2 := by
      filter_upwards [(EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        |>.continuous.continuousAt (Ioi_mem_nhds hpos)] with y hy
      have hy' : 0 < y 2 := hy
      rw [abs_of_neg (by linarith : -(1 / 2) * y 2 < 0)]; ring
    rw [hev.fderiv_eq]
    exact (((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      (x := x₀)).const_mul (1 / 2)).fderiv
  have hd_V : ∀ v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) x₀ v =
        x₀ 0 * v 0 + x₀ 1 * v 1 + x₀ 2 * v 2 := by
    intro v
    have h0 :=
      ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := x₀)).pow 2
    have h1 :=
      ((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := x₀)).pow 2
    have h2 :=
      ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := x₀)).pow 2
    have hV_fn : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) =
        fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) *
          (((fun x : EuclideanSpace ℝ (Fin 3) ↦ (EuclideanSpace.proj 0) x ^ 2) +
            fun x : EuclideanSpace ℝ (Fin 3) ↦ (EuclideanSpace.proj 1) x ^ 2) +
            fun x : EuclideanSpace ℝ (Fin 3) ↦ (EuclideanSpace.proj 2) x ^ 2) y := rfl
    rw [hV_fn, (((h0.add h1).add h2).const_mul (1 / 2)).fderiv]; simp [Nat.cast_ofNat]; ring
  have hsign : Real.sign (-(1 / 2) * x₀ 2) = -1 := by rw [Real.sign_of_neg]; simp [x₀]
  refine ⟨?_, ?_⟩
  · simp only [inverseFeedbackCorrection_def, Finset.sum_singleton]
    rw [hd_abs, hsign, hd_V]; simp [x₀]; norm_num
  · rw [hd_abs, hsign, hd_V]; simp [x₀]

end Papers.arxiv_2503_18006

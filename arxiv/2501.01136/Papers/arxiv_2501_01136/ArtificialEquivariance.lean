module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Bousias, Stefanos Pertigkiozoglou,
   Kostas Daniilidis, George Pappas, "Symmetries-enhanced Multi-Agent Reinforcement Learning",
   arXiv:2501.01136 (v2), https://arxiv.org/abs/2501.01136. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2501_01136.PushforwardExtension
public import Papers.arxiv_2501_01136.LiftedEquivalence

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Artificial Equivariance and Sharp Repaired Proposition 1

Top-level Section 4 module re-exporting `Papers.arxiv_2501_01136.PushforwardExtension`
(pushforward action `lemma_push_forward` and equivariant input extension
`theorem_equivariant_input_extension`) and `Papers.arxiv_2501_01136.LiftedEquivalence`
(constrained trajectory equivalence `remark_trajectory_identical_constrained`, problem
equivalence `proposition_equivariant_problem_equivalence`, and the `N = 2` counterexample
`not_exists_equivariant_lifted_optimal_policy_exp2`), and formalizing the sharp repaired
equivariance theorems for Proposition 1 in Section 4
(`files/DynamicalSystemSymmetries.tex:52-66`) and Appendix I (`files/Appendix.tex:55-76`) of
Bousias, Pertigkiozoglou, Daniilidis, and Pappas, *Symmetries-enhanced Multi-Agent Reinforcement
Learning* (`arXiv:2501.01136v2`), proved under standard Lean axioms:

1. **Unconstrained extended HJB repair**: `liftedHjbHamiltonian`,
   `proposition_equivariant_problem_unconstrained_hjb`, and the `N = 2` non-vacuity witness
   `non_vacuity_unconstrained_hjb_exp2`.
2. **Equivariant retraction repair**: `proposition_equivariant_problem_equivariant_retraction` when
   both `h_U` and `embedOriginalInput I G f ∘ h_U` are `G`-equivariant, together with the `N = 2`
   non-vacuity witness `non_vacuity_equivariant_retraction_exp2`.

## Main declarations

All declarations below belong to namespace `Papers.arxiv_2501_01136` (together with all public
re-exports from `PushforwardExtension` and `LiftedEquivalence`):
* `liftedHjbHamiltonian`, `proposition_equivariant_problem_unconstrained_hjb`,
  `non_vacuity_unconstrained_hjb_exp2`, `proposition_equivariant_problem_equivariant_retraction`,
  `non_vacuity_equivariant_retraction_exp2`.

## Source correspondence

Corresponds to `arXiv:2501.01136v2`:
* `files/DynamicalSystemSymmetries.tex:52-66`, `files/Appendix.tex:55-76`:
  `liftedHjbHamiltonian`, `proposition_equivariant_problem_unconstrained_hjb`,
  `non_vacuity_unconstrained_hjb_exp2`, `proposition_equivariant_problem_equivariant_retraction`,
  `non_vacuity_equivariant_retraction_exp2`.

## Formalization notes

* Literal Part 2 of Proposition 1 is refuted for the
  constrained problem in `LiftedEquivalence.lean`
  (`not_exists_equivariant_lifted_optimal_policy_exp2`). Sharp repairs hold for the unconstrained
  extended HJB problem (`proposition_equivariant_problem_unconstrained_hjb`,
  `non_vacuity_unconstrained_hjb_exp2`) or when both `h_U` and `embedOriginalInput ∘ h_U` are
  `G`-equivariant (`proposition_equivariant_problem_equivariant_retraction`, witnessed by
  `non_vacuity_equivariant_retraction_exp2`).
-/

public section

namespace Papers.arxiv_2501_01136

open Function Manifold MeasureTheory Set Topology
open scoped ContDiff Manifold Topology Papers.arxiv_2501_01136

/-! #### Sharp Repaired Theorems for Proposition 1 -/

section RepairedProposition1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (G : Type*)
  {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]

/-- Instantaneous multi-robot HJB Hamiltonian for the unconstrained extended control system `F`. -/
noncomputable def liftedHjbHamiltonian {N : ℕ} (f : ControlSystem I M U)
    (L_ext : (Fin N → M) → (Fin N → extendedInputSubmodule I G f) → ℝ)
    (V : (Fin N → M) → ℝ) (x : Fin N → M)
    (û : Fin N → extendedInputSubmodule I G f) : ℝ :=
  L_ext x û + ∑ i : Fin N,
    mfderiv I 𝓘(ℝ, ℝ) (fun z ↦ V (Function.update x i z)) (x i)
      (extendedControlSystem I G f (û i) (x i))

omit [IsManifold I ∞ M] in
private lemma liftedHjb_slice_smul {N : ℕ} {V : (Fin N → M) → ℝ} (hV : IsInvariant G V)
    (g : G) (x : Fin N → M) (i : Fin N)
    (hdV : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z ↦ V (Function.update x i z)) (x i))
    (v : TangentSpace I (x i)) :
    mfderiv I 𝓘(ℝ, ℝ) (fun z ↦ V (Function.update (g • x) i z)) (g • x i)
        (mfderiv I I (g • ·) (x i) v) =
      mfderiv I 𝓘(ℝ, ℝ) (fun z ↦ V (Function.update x i z)) (x i) v := by
  have hcomp_val : (fun z ↦ V (Function.update (g • x) i z)) =
      (fun w ↦ V (Function.update x i w)) ∘ (g⁻¹ • ·) := by
    funext z
    have hupd : Function.update (g • x) i z = g • Function.update x i (g⁻¹ • z) := by
      ext j; by_cases hji : j = i <;> simp [hji, smul_inv_smul]
    rw [Function.comp_apply, hupd, hV.apply]
  have hd_inv : MDifferentiableAt I I (g⁻¹ • ·) (g • x i) :=
    (contMDiff_const_smul (I := I) (n := ∞) g⁻¹).mdifferentiable (by simp) (g • x i)
  have hd_smul : MDifferentiableAt I I (g • ·) (x i) :=
    (contMDiff_const_smul (I := I) (n := ∞) g).mdifferentiable (by simp) (x i)
  have hdV' : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun w ↦ V (Function.update x i w)) (g⁻¹ • (g • x i)) := by rwa [inv_smul_smul]
  have hcomp := mvfderiv_comp_apply (g • x i) hdV' hd_inv (mfderiv I I (g • ·) (x i) v)
  have hid : mfderiv I I (g⁻¹ • ·) (g • x i) (mfderiv I I (g • ·) (x i) v) = v := by
    have hcomp_id : ((fun z : M ↦ g⁻¹ • z) ∘ (fun z : M ↦ g • z)) = id := funext (inv_smul_smul g)
    have h := DFunLike.congr_fun (mfderiv_comp (x i) hd_inv hd_smul) v
    change mfderiv I I ((fun z : M ↦ g⁻¹ • z) ∘ (fun z : M ↦ g • z)) (x i) v = _ at h
    rw [hcomp_id, mfderiv_id] at h; exact h.symm
  rw [hid] at hcomp
  rw [← mvfderiv_apply_eq_mfderiv_apply, hcomp_val, hcomp, inv_smul_smul,
    mvfderiv_apply_eq_mfderiv_apply]

private lemma liftedHjb_isMinOn_smul_iff {N : ℕ} (f : ControlSystem I M U)
    {L_ext : (Fin N → M) → (Fin N → extendedInputSubmodule I G f) → ℝ}
    (hL_ext : IsInvariantObjective G L_ext) {V : (Fin N → M) → ℝ} (hV : IsInvariant G V)
    (g : G) (x : Fin N → M)
    (hdV : ∀ i : Fin N, MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z ↦ V (Function.update x i z)) (x i))
    (û : Fin N → extendedInputSubmodule I G f) :
    IsMinOn (liftedHjbHamiltonian I G f L_ext V (g • x)) Set.univ (g • û) ↔
      IsMinOn (liftedHjbHamiltonian I G f L_ext V x) Set.univ û := by
  have hF := theorem_equivariant_input_extension I G f
  have hsmul : ∀ w : Fin N → extendedInputSubmodule I G f,
      liftedHjbHamiltonian I G f L_ext V (g • x) (g • w) =
        liftedHjbHamiltonian I G f L_ext V x w := fun w ↦ by
    simp only [liftedHjbHamiltonian, hL_ext.apply g x w]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show extendedControlSystem I G f ((g • w) i) ((g • x) i) =
      mfderiv I I (g • ·) (x i) (extendedControlSystem I G f (w i) (x i)) from
      (hF.apply g (x i) (w i)).symm]
    exact liftedHjb_slice_smul I G hV g x i (hdV i) _
  simp only [isMinOn_iff, Set.mem_univ, forall_const]
  refine ⟨fun h w ↦ ?_, fun h w ↦ ?_⟩
  · have hw := h (g • w); rwa [hsmul û, hsmul w] at hw
  · have hw := h (g⁻¹ • w); rwa [← hsmul û, ← hsmul (g⁻¹ • w), smul_inv_smul] at hw

/-- Sharp repair (a) of Proposition 1: for the unconstrained extended control system
`extendedControlSystem I G f` with any `G`-invariant extended objective `L_ext` and `G`-invariant
smooth value function `V`, (1) every unique HJB minimizer policy `πHatStar` is `G`-equivariant,
and (2) if `G` acts freely on `M` and `0 < N`, any pointwise HJB minimizer selector `π₀` admits a
`G`-equivariant HJB minimizer `πHat_eq`. -/
theorem proposition_equivariant_problem_unconstrained_hjb {N : ℕ} (f : ControlSystem I M U)
    {L_ext : (Fin N → M) → (Fin N → extendedInputSubmodule I G f) → ℝ}
    (hL_ext : IsInvariantObjective G L_ext) {V : (Fin N → M) → ℝ} (hV : IsInvariant G V)
    (hdV : ∀ (x : Fin N → M) (i : Fin N),
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z ↦ V (Function.update x i z)) (x i)) :
    (∀ πHatStar : (Fin N → M) → (Fin N → extendedInputSubmodule I G f),
      (∀ (x : Fin N → M) (û : Fin N → extendedInputSubmodule I G f),
        IsMinOn (liftedHjbHamiltonian I G f L_ext V x) Set.univ û ↔ û = πHatStar x) →
      IsEquivariant G πHatStar) ∧
    (IsFreeAction G M → 0 < N →
      ∀ π₀ : (Fin N → M) → (Fin N → extendedInputSubmodule I G f),
        (∀ x : Fin N → M, IsMinOn (liftedHjbHamiltonian I G f L_ext V x) Set.univ (π₀ x)) →
        ∃ πHat_eq : (Fin N → M) → (Fin N → extendedInputSubmodule I G f),
          IsEquivariant G πHat_eq ∧ ∀ x : Fin N → M,
            IsMinOn (liftedHjbHamiltonian I G f L_ext V x) Set.univ (πHat_eq x)) := by
  classical
  refine ⟨fun πHatStar huniq ↦ (isEquivariant_iff _ _).mpr fun g x ↦ ?_,
    fun hfree hN π₀ hπ₀ ↦ ?_⟩
  · have hmin := (huniq x (πHatStar x)).mpr rfl
    exact ((huniq (g • x) (g • πHatStar x)).mp
      ((liftedHjb_isMinOn_smul_iff I G f hL_ext hV g x (hdV x) (πHatStar x)).mpr hmin)).symm
  · have hfreePi : IsFreeAction G (Fin N → M) := (isFreeAction_iff _ _).mpr fun x g ↦
      ⟨fun hg ↦ (hfree.smul_eq_self_iff (x ⟨0, hN⟩) g).mp (congrFun hg ⟨0, hN⟩),
        fun h ↦ h ▸ one_smul G x⟩
    let base : (Fin N → M) → (Fin N → M) := fun x ↦ (Quotient.mk (MulAction.orbitRel G _) x).out
    have horb : ∀ x : Fin N → M, ∃ g : G, g • base x = x := fun x ↦ MulAction.mem_orbit_iff.mp
      (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G _) x)).symm)
    let frame : (Fin N → M) → G := fun x ↦ (horb x).choose
    have hframe : ∀ x : Fin N → M, frame x • base x = x := fun x ↦ (horb x).choose_spec
    have hframe_eq : ∀ (g : G) (x : Fin N → M), frame (g • x) = g * frame x := fun g x ↦ by
      have hb : base (g • x) = base x := congrArg Quotient.out (Quotient.sound ⟨g, rfl⟩)
      apply hfreePi.smul_right_injective (base x); dsimp only
      rw [← hb, hframe (g • x), hb, mul_smul, hframe x]
    refine ⟨fun x ↦ frame x • π₀ (base x), (isEquivariant_iff _ _).mpr fun g x ↦ ?_, fun x ↦ ?_⟩
    · have hb : base (g • x) = base x := congrArg Quotient.out (Quotient.sound ⟨g, rfl⟩)
      rw [hframe_eq g x, hb, mul_smul]
    · have hs := (liftedHjb_isMinOn_smul_iff I G f hL_ext hV (frame x) (base x)
        (hdV (base x)) (π₀ (base x))).mpr (hπ₀ (base x))
      rwa [hframe x] at hs

private lemma fromTangentSpace_pushforward_expControlSystem (g : Multiplicative ℝ) (u y : ℝ) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) y
        (pushforwardAutomorphism 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ g (expControlSystem u) y) =
      u * Real.exp (-Multiplicative.toAdd g + y) := by
  have h := mfderiv_multiplicativeReal_smul g (g⁻¹ • y) (expControlSystem u (g⁻¹ • y))
  rw [← pushforwardAutomorphism_apply_smul, smul_inv_smul] at h
  rw [h, fromTangentSpace_expControlSystem, multiplicativeReal_smul_def, toAdd_inv]

private lemma expControlSystem_extendedInput_eq_smul
    (û : extendedInputSubmodule 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem) :
    û = (NormedSpace.fromTangentSpace (𝕜 := ℝ) 0 (û.1 0)) •
      embedOriginalInput 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem 1 := by
  suffices h : ∀ V ∈ extendedInputSubmodule 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem,
      V = (NormedSpace.fromTangentSpace (𝕜 := ℝ) 0 (V 0)) • expControlSystem 1 from
    Subtype.ext ((h û.1 û.2).trans (by simp))
  intro V hV
  rw [extendedInputSubmodule_def] at hV
  induction hV using Submodule.span_induction with
  | mem _ hW =>
    rcases hW with ⟨g, u, rfl⟩; ext x
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
    rw [← pushforwardAutomorphism_apply_eq_vectorFieldPushforwardRep]
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        (pushforwardAutomorphism 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ g (expControlSystem u) x) =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) 0
          (pushforwardAutomorphism 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ g (expControlSystem u) 0)) •
          expControlSystem 1 x)
    rw [map_smul, smul_eq_mul, fromTangentSpace_expControlSystem,
      fromTangentSpace_pushforward_expControlSystem,
      fromTangentSpace_pushforward_expControlSystem]
    simp [Real.exp_add, mul_assoc]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => (conv_lhs => rw [h₁, h₂]); simp [add_smul]
  | smul _ _ _ h₁ => (conv_lhs => rw [h₁]); simp [smul_smul]

/-- Non-vacuity witness for `proposition_equivariant_problem_unconstrained_hjb` (`N = 2`),
jointly witnessing `IsFreeAction`, `IsInvariantObjective`, `IsInvariant`, differentiability of
`VZero`, unique HJB optimality, equivariance, and nontriviality `πHatStar 0 ≠ 0`. -/
theorem non_vacuity_unconstrained_hjb_exp2 :
    let VZero : (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
    let L_ext : (Fin 2 → ℝ) →
        (Fin 2 → extendedInputSubmodule 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem) → ℝ :=
      fun x û ↦ (x 0 - x 1) ^ 2 + (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x 0)
        (extendedControlSystem 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem (û 0) (x 0)) + 1) ^ 2 +
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x 1) (extendedControlSystem 𝓘(ℝ, ℝ)
          (Multiplicative ℝ) expControlSystem (û 1) (x 1)) + 1) ^ 2
    let πHatStar : (Fin 2 → ℝ) → (Fin 2 →
        extendedInputSubmodule 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem) := fun x i ↦
      (-Real.exp (-x i)) • embedOriginalInput 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem 1
    IsFreeAction (Multiplicative ℝ) ℝ ∧ IsInvariantObjective (Multiplicative ℝ) L_ext ∧
      IsInvariant (Multiplicative ℝ) VZero ∧
      (∀ (x : Fin 2 → ℝ) (i : Fin 2),
        MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z ↦ VZero (Function.update x i z)) (x i)) ∧
      (∀ x û, IsMinOn (liftedHjbHamiltonian 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem
        L_ext VZero x) Set.univ û ↔ û = πHatStar x) ∧
      IsEquivariant (Multiplicative ℝ) πHatStar ∧ πHatStar 0 ≠ 0 := by
  intro VZero L_ext πHatStar
  have hstar (x : Fin 2 → ℝ) (i : Fin 2) : NormedSpace.fromTangentSpace (𝕜 := ℝ) (x i)
      ((πHatStar x i).1 (x i)) = -1 := by
    simp [πHatStar, Real.exp_neg]
  refine ⟨((isLieGroupTorsor_iff _ _ _ _).mp isLieGroupTorsor_multiplicative_real).2.1,
    (isInvariantObjective_iff _ _).mpr fun g x û ↦ ?_, (isInvariant_iff _ _).mpr fun _ _ ↦ rfl,
    fun _ _ ↦ mdifferentiableAt_const, fun x û ↦ ?_,
    (isEquivariant_iff _ _).mpr fun g x ↦ ?_, fun h0 ↦ ?_⟩
  · dsimp only [L_ext]; simp only [Pi.smul_apply, extendedControlSystem_apply,
      coe_smul_extendedInputSubmodule, Manifold.vectorFieldPushforwardRep_apply_smul,
      mfderiv_multiplicativeReal_smul, multiplicativeReal_smul_def, add_sub_add_left_eq_sub]
  · have hH : ∀ w, liftedHjbHamiltonian 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem
        L_ext VZero x w = L_ext x w := fun w ↦ by
      refine (congrArg (L_ext x w + ·) (Finset.sum_eq_zero fun i _ ↦ ?_)).trans (add_zero _)
      change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ ↦ (0 : ℝ)) (x i)) _ = 0; simp
    simp only [isMinOn_iff, Set.mem_univ, forall_const, hH]
    refine ⟨fun h ↦ ?_, fun h w ↦ ?_⟩
    · have hle := h (πHatStar x); simp only [L_ext, extendedControlSystem_apply, hstar] at hle
      rw [neg_add_cancel, zero_pow two_ne_zero, add_zero, add_zero, add_assoc] at hle
      have hsum := (add_le_iff_nonpos_right _).mp hle
      funext i
      have hi : NormedSpace.fromTangentSpace (𝕜 := ℝ) (x i) ((û i).1 (x i)) + 1 = 0 := by
        have h01 : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
        rcases h01 with rfl | rfl
        · exact sq_eq_zero_iff.mp (le_antisymm
            (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hsum) (sq_nonneg _))
        · exact sq_eq_zero_iff.mp (le_antisymm
            (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hsum) (sq_nonneg _))
      rw [expControlSystem_extendedInput_eq_smul (û i)] at hi ⊢; dsimp only [πHatStar]; congr 1
      have hv : NormedSpace.fromTangentSpace (𝕜 := ℝ) (x i) (((NormedSpace.fromTangentSpace
          (𝕜 := ℝ) 0 ((û i).1 0)) • embedOriginalInput 𝓘(ℝ, ℝ) (Multiplicative ℝ)
          expControlSystem 1).1 (x i)) =
          NormedSpace.fromTangentSpace (𝕜 := ℝ) 0 ((û i).1 0) * Real.exp (x i) := by
        simp
      rw [Real.exp_neg, ← neg_one_mul, eq_mul_inv_iff_mul_eq₀ (Real.exp_ne_zero (x i))]; linarith
    · subst h; simp only [L_ext, extendedControlSystem_apply, hstar]
      nlinarith [sq_nonneg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x 0) ((w 0).1 (x 0)) + 1),
        sq_nonneg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x 1) ((w 1).1 (x 1)) + 1)]
  · have hsmul_star (g : Multiplicative ℝ) (c : ℝ) :
        g • (c • embedOriginalInput 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem 1) =
          (c * Real.exp (-Multiplicative.toAdd g)) •
            embedOriginalInput 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem 1 := by
      ext z
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).injective
      rw [coe_smul_extendedInputSubmodule]
      have hcoe : (c • embedOriginalInput 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem 1).1 =
          c • expControlSystem 1 := by simp
      rw [hcoe, map_smul, ← pushforwardAutomorphism_apply_eq_vectorFieldPushforwardRep]
      change NormedSpace.fromTangentSpace (𝕜 := ℝ) z
          (c • pushforwardAutomorphism 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ g (expControlSystem 1) z) =
        _
      rw [map_smul, smul_eq_mul, fromTangentSpace_pushforward_expControlSystem]
      simp [Real.exp_add, mul_assoc]
    ext i
    dsimp only [πHatStar]
    simp only [Pi.smul_apply, hsmul_star, multiplicativeReal_smul_def, neg_add, Real.exp_add]
    congr 1
    ring_nf
  · have := hstar 0 0; rw [h0] at this; simp at this

private lemma isMultiRobotTrajectory_smul_local [MulAction G U] {N : ℕ}
    {f : ControlSystem I M U} (hf : IsEquivariantDynamics I G f) (g : G) (T : ℝ)
    {x₀ : Fin N → M} {x : ℝ → Fin N → M} {u : ℝ → Fin N → U}
    (htraj : IsMultiRobotTrajectory I f T x₀ x u) :
    IsMultiRobotTrajectory I f T (g • x₀) (fun t ↦ g • x t) (fun t ↦ g • u t) := by
  rw [isMultiRobotTrajectory_iff] at htraj ⊢; intro i
  have hi := (isRobotTrajectory_iff _ _ _ _ _ _).mp (htraj i)
  rw [isRobotTrajectory_iff]; refine ⟨congrArg (g • ·) hi.1, fun t ht ↦ ?_⟩
  have hsmul : HasMFDerivAt I I (g • ·) (x t i) (mfderiv I I (g • ·) (x t i)) :=
    ((contMDiff_const_smul (I := I) (n := ∞) g).mdifferentiable (by simp) (x t i)).hasMFDerivAt
  have hderiv : (mfderiv I I (g • ·) (x t i)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (f (u t i) (x t i))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (f (g • u t i) (g • x t i)) := ContinuousLinearMap.ext fun v ↦ by
    change mfderiv I I (g • ·) (x t i)
        (((1 : ℝ →L[ℝ] ℝ).smulRight (f (u t i) (x t i))) (v : ℝ)) =
      ((1 : ℝ →L[ℝ] ℝ).smulRight (f (g • u t i) (g • x t i))) (v : ℝ)
    simp [hf.apply g (x t i) (u t i)]
  exact (hsmul.comp_hasMFDerivWithinAt t (hi.2 t ht)).congr_mfderiv hderiv

private lemma isEquivariant_of_unique_optimalControlPolicy_local [MulAction G U] {N : ℕ}
    {L : (Fin N → M) → (Fin N → U) → ℝ} {f : ControlSystem I M U}
    (hprob : IsEquivariantProblem I G L f) {T : ℝ} {πStar : (Fin N → M) → (Fin N → U)}
    (hopt : IsOptimalControlPolicy I f L T πStar)
    (huniq : ∀ π : (Fin N → M) → (Fin N → U), IsOptimalControlPolicy I f L T π → π = πStar) :
    IsEquivariant G πStar := by
  rw [isOptimalControlPolicy_iff] at hopt; rcases (isEquivariantProblem_iff I G L f).mp hprob with
    ⟨hL, hf⟩; rw [isEquivariant_iff]; intro g x₀_arg
  let πg : (Fin N → M) → (Fin N → U) := fun x ↦ g • πStar (g⁻¹ • x)
  have hopt_g : IsOptimalControlPolicy I f L T πg := by
    rw [isOptimalControlPolicy_iff]; intro y₀; obtain ⟨x, htraj, hint, hmin⟩ := hopt (g⁻¹ • y₀)
    have hcon : (fun τ ↦ L (g • x τ) (πg (g • x τ))) = fun τ ↦ L (x τ) (πStar (x τ)) := by
      funext τ; simp [πg, inv_smul_smul, hL.apply]
    refine ⟨fun t ↦ g • x t, ?_, ?_, fun y' u' htraj' hint' ↦ ?_⟩
    · have h := isMultiRobotTrajectory_smul_local I G hf g T htraj
      have hctrl : (fun t ↦ g • πStar (x t)) = fun t ↦ πg (g • x t) := by
        funext t; simp [πg, inv_smul_smul]
      rwa [smul_inv_smul, hctrl] at h
    · rwa [hcon]
    · have hle := hmin (fun t ↦ g⁻¹ • y' t) (fun t ↦ g⁻¹ • u' t)
        (isMultiRobotTrajectory_smul_local I G hf g⁻¹ T htraj')
        (by simpa [hL.apply] using hint')
      have hcost_r : trajectoryCost L T (fun t ↦ g⁻¹ • y' t) (fun t ↦ g⁻¹ • u' t) =
          trajectoryCost L T y' u' := by simp [trajectoryCost_def, hL.apply]
      have hcost_l : trajectoryCost L T (fun t ↦ g • x t) (fun t ↦ πg (g • x t)) =
          trajectoryCost L T x (fun t ↦ πStar (x t)) := by simp [trajectoryCost_def, hcon]
      linarith
  simpa [πg, inv_smul_smul] using (congrFun (huniq πg hopt_g) (g • x₀_arg)).symm

/-- Sharp repair (b) of Proposition 1: when `h_U` is a linear left-inverse retraction such that both
`h_U` and `embedOriginalInput I G f ∘ h_U` are `G`-equivariant, `embedOriginalInput I G f` and `f`
are necessarily `G`-equivariant, and constrained Problem `(\ref{eq:equivariant_problem})` preserves
`G`-equivariance of unique optimal policies and their canonical lifts. -/
theorem proposition_equivariant_problem_equivariant_retraction [AddCommGroup U] [Module ℝ U]
    [MulAction G U] {N : ℕ} (f : ControlSystem I M U)
    {h_U : extendedInputSubmodule I G f →ₗ[ℝ] U}
    (hh_U : Function.LeftInverse h_U (embedOriginalInput I G f))
    (hhU_eq : IsEquivariant G (h_U : extendedInputSubmodule I G f → U))
    (hproj_eq : IsEquivariant G (embedOriginalInput I G f ∘ h_U))
    {L : (Fin N → M) → (Fin N → U) → ℝ} (hL : IsInvariantObjective G L) (T : ℝ) :
    IsEquivariant G (embedOriginalInput I G f) ∧ IsEquivariantDynamics I G f ∧
    (∀ πHatStar : (Fin N → M) → (Fin N → extendedInputSubmodule I G f),
      IsOptimalLiftedPolicy I G f h_U L T πHatStar →
      (∀ π : (Fin N → M) → (Fin N → U),
        IsOptimalControlPolicy I f L T π → π = fun x i ↦ h_U (πHatStar x i)) →
      IsEquivariant G (fun x i ↦ h_U (πHatStar x i)) ∧
      IsOptimalLiftedPolicy I G f h_U L T
        (fun x i ↦ embedOriginalInput I G f (h_U (πHatStar x i))) ∧
      IsEquivariant G (fun x i ↦ embedOriginalInput I G f (h_U (πHatStar x i)))) ∧
    (∀ πHatStar : (Fin N → M) → (Fin N → extendedInputSubmodule I G f),
      IsOptimalLiftedPolicy I G f h_U L T πHatStar →
      (∀ πHat : (Fin N → M) → (Fin N → extendedInputSubmodule I G f),
        IsOptimalLiftedPolicy I G f h_U L T πHat → πHat = πHatStar) →
      IsEquivariant G πHatStar) := by
  have hemb_eq : IsEquivariant G (embedOriginalInput I G f) :=
    (isEquivariant_iff _ _).mpr fun g u ↦ by
      have h2 := hproj_eq.apply g (embedOriginalInput I G f u)
      rwa [Function.comp_apply, hhU_eq.apply g _, hh_U u, Function.comp_apply, hh_U u] at h2
  have hf_eq : IsEquivariantDynamics I G f :=
    (isEquivariantDynamics_iff_vectorFieldPushforwardRep I G f).mpr fun g u ↦ by
      simpa [coe_smul_extendedInputSubmodule] using (congrArg Subtype.val (hemb_eq.apply g u)).symm
  have hprob : IsEquivariantProblem I G L f := (isEquivariantProblem_iff I G L f).mpr ⟨hL, hf_eq⟩
  have hequiv := proposition_equivariant_problem_equivalence I G f hh_U L T
  refine ⟨hemb_eq, hf_eq, ?_, ?_⟩
  · intro πHatStar hopt huniq
    let πStar : (Fin N → M) → (Fin N → U) := fun x i ↦ h_U (πHatStar x i)
    have hopt_orig := (hequiv.1 πHatStar).mp hopt
    have hπStar_eq := isEquivariant_of_unique_optimalControlPolicy_local I G hprob hopt_orig huniq
    refine ⟨hπStar_eq, (hequiv.2.1 πStar).mp hopt_orig, (isEquivariant_iff _ _).mpr fun g x ↦ ?_⟩
    funext i; have hi := congrFun (hπStar_eq.apply g x) i
    simp only [Pi.smul_apply] at hi ⊢; rw [hi, hemb_eq.apply g (πStar x i)]
  · intro πHatStar hopt huniq
    have hπStar_eq : IsEquivariant G (fun x i ↦ h_U (πHatStar x i)) := by
      refine isEquivariant_of_unique_optimalControlPolicy_local I G hprob
        ((hequiv.1 πHatStar).mp hopt) fun π hπ ↦ ?_
      have heq_pi := huniq _ ((hequiv.2.1 π).mp hπ)
      ext x i; simpa [hh_U (π x i)] using congrArg
        (fun p : (Fin N → M) → (Fin N → extendedInputSubmodule I G f) ↦ h_U (p x i)) heq_pi
    have hcanon : πHatStar = fun x i ↦ embedOriginalInput I G f (h_U (πHatStar x i)) :=
      (huniq _ ((hequiv.2.1 _).mp ((hequiv.1 πHatStar).mp hopt))).symm
    rw [hcanon, isEquivariant_iff]; intro g x; funext i
    have hi := congrFun (hπStar_eq.apply g x) i
    simp only [Pi.smul_apply] at hi ⊢; rw [hi, hemb_eq.apply g _]

private lemma constControlSystem_mem_eq (V : SmoothVectorField 𝓘(ℝ, ℝ) ℝ)
    (hV : V ∈ extendedInputSubmodule 𝓘(ℝ, ℝ) (Multiplicative ℝ)
      (fun u : ℝ ↦ modelSpaceSmoothVectorField (fun _ : ℝ ↦ u) contDiff_const)) :
    ∀ x : ℝ, NormedSpace.fromTangentSpace (𝕜 := ℝ) x (V x) =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) 0 (V 0) := by
  rw [extendedInputSubmodule_def] at hV
  induction hV using Submodule.span_induction with
  | mem _ hW =>
    rcases hW with ⟨g, u, rfl⟩
    intro x
    have h1 : NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        (Manifold.vectorFieldPushforwardRep 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ g
          (modelSpaceSmoothVectorField (fun _ : ℝ ↦ u) contDiff_const) x) = u := by
      rw [← pushforwardAutomorphism_apply_eq_vectorFieldPushforwardRep,
        pushforwardAutomorphism_multiplicativeReal_modelSpace]
    have h2 : NormedSpace.fromTangentSpace (𝕜 := ℝ) 0
        (Manifold.vectorFieldPushforwardRep 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ g
          (modelSpaceSmoothVectorField (fun _ : ℝ ↦ u) contDiff_const) 0) = u := by
      rw [← pushforwardAutomorphism_apply_eq_vectorFieldPushforwardRep,
        pushforwardAutomorphism_multiplicativeReal_modelSpace]
    exact h1.trans h2.symm
  | zero => intro x; simp
  | add V₁ V₂ _ _ ih₁ ih₂ => intro x; simp [ih₁ x, ih₂ x]
  | smul c V₁ _ ih => intro x; simp [ih x]

private lemma pushforwardRep_constControlSystem (g : Multiplicative ℝ)
    {V : SmoothVectorField 𝓘(ℝ, ℝ) ℝ}
    (hV : V ∈ extendedInputSubmodule 𝓘(ℝ, ℝ) (Multiplicative ℝ)
      (fun u : ℝ ↦ modelSpaceSmoothVectorField (fun _ : ℝ ↦ u) contDiff_const)) :
    Manifold.vectorFieldPushforwardRep 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ g V = V := by
  rw [extendedInputSubmodule_def] at hV
  induction hV using Submodule.span_induction with
  | mem _ hW =>
    rcases hW with ⟨h, u, rfl⟩
    ext x
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
    rw [← mul_apply_eq_comp, ← map_mul]
    have h1 : NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        (Manifold.vectorFieldPushforwardRep 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ (g * h)
          (modelSpaceSmoothVectorField (fun _ : ℝ ↦ u) contDiff_const) x) = u := by
      rw [← pushforwardAutomorphism_apply_eq_vectorFieldPushforwardRep,
        pushforwardAutomorphism_multiplicativeReal_modelSpace]
    have h2 : NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        (Manifold.vectorFieldPushforwardRep 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ h
          (modelSpaceSmoothVectorField (fun _ : ℝ ↦ u) contDiff_const) x) = u := by
      rw [← pushforwardAutomorphism_apply_eq_vectorFieldPushforwardRep,
        pushforwardAutomorphism_multiplicativeReal_modelSpace]
    exact h1.trans h2.symm
  | zero => simp
  | add V₁ V₂ _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | smul c V₁ _ ih => rw [map_smul, ih]

private lemma constControlSystem_eq_embed
    (û : extendedInputSubmodule 𝓘(ℝ, ℝ) (Multiplicative ℝ)
      (fun u : ℝ ↦ modelSpaceSmoothVectorField (fun _ : ℝ ↦ u) contDiff_const)) :
    û = embedOriginalInput 𝓘(ℝ, ℝ) (Multiplicative ℝ)
      (fun u : ℝ ↦ modelSpaceSmoothVectorField (fun _ : ℝ ↦ u) contDiff_const)
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) 0 ((û : SmoothVectorField 𝓘(ℝ, ℝ) ℝ) 0)) := by
  apply Subtype.ext
  ext x
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) x (û.1 x) =
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x
      ((embedOriginalInput 𝓘(ℝ, ℝ) (Multiplicative ℝ)
        (fun u : ℝ ↦ modelSpaceSmoothVectorField (fun _ : ℝ ↦ u) contDiff_const)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) 0 (û.1 0)) : SmoothVectorField 𝓘(ℝ, ℝ) ℝ) x)
  rw [coe_embedOriginalInput]
  rw [fromTangentSpace_modelSpaceSmoothVectorField]
  exact constControlSystem_mem_eq û.1 û.2 x

private lemma constControlSystem_traj (x₀ : Fin 2 → ℝ) :
    IsMultiRobotTrajectory 𝓘(ℝ, ℝ)
      (fun u : ℝ ↦ modelSpaceSmoothVectorField (fun _ : ℝ ↦ u) contDiff_const)
      1 x₀ (fun t i ↦ x₀ i - t) (fun _ _ ↦ -1) := by
  rw [isMultiRobotTrajectory_iff]
  intro i
  rw [isRobotTrajectory_iff]
  refine ⟨sub_zero (x₀ i), fun t _ ↦ ?_⟩
  have hd : HasDerivAt (fun s : ℝ ↦ x₀ i - s) (-1) t := (hasDerivAt_id' t).const_sub (x₀ i)
  have hclm : ((1 : ℝ →L[ℝ] ℝ).smulRight
        (modelSpaceSmoothVectorField (fun _ : ℝ ↦ (-1 : ℝ)) contDiff_const (x₀ i - t))) =
      (ContinuousLinearMap.id ℝ ℝ).smulRight (-1 : ℝ) :=
    ContinuousLinearMap.ext fun v ↦ by
      have hv : NormedSpace.fromTangentSpace (𝕜 := ℝ) (x₀ i - t)
          (modelSpaceSmoothVectorField (fun _ : ℝ ↦ (-1 : ℝ)) contDiff_const (x₀ i - t)) =
          (-1 : ℝ) :=
        fromTangentSpace_modelSpaceSmoothVectorField _ _ _
      change (v : ℝ) * NormedSpace.fromTangentSpace (𝕜 := ℝ) (x₀ i - t)
          (modelSpaceSmoothVectorField (fun _ : ℝ ↦ (-1 : ℝ)) contDiff_const (x₀ i - t)) =
        (v : ℝ) * (-1 : ℝ)
      rw [hv]
  exact hd.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt.congr_mfderiv hclm.symm

private lemma constControlSystem_unique_optimal
    (L : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
    (hL_nonneg : ∀ x u, 0 ≤ L x u)
    (hL_zero : ∀ x u, L x u = 0 → ∀ i : Fin 2, u i = -1)
    (hL_min : ∀ x, L x (fun _ ↦ -1) = 0)
    {π : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hopt : IsOptimalControlPolicy 𝓘(ℝ, ℝ)
      (fun u : ℝ ↦ modelSpaceSmoothVectorField (fun _ : ℝ ↦ u) contDiff_const) L 1 π) :
    π = fun _ _ ↦ -1 := by
  let f_const : ControlSystem 𝓘(ℝ, ℝ) ℝ ℝ :=
    fun u ↦ modelSpaceSmoothVectorField (fun _ : ℝ ↦ u) contDiff_const
  ext x₀ i
  obtain ⟨x, htraj, hint, hmin⟩ := (isOptimalControlPolicy_iff _ _ _ _ _).mp hopt x₀
  rw [isMultiRobotTrajectory_iff] at htraj
  have htraj_i : ∀ j : Fin 2, x 0 j = x₀ j ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s ↦ x s j) (Set.Icc 0 1) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (f_const (π (x t) j) (x t j))) :=
    fun j ↦ (isRobotTrajectory_iff _ _ _ _ _ _).mp (htraj j)
  have hx0 : x 0 = x₀ := funext fun j ↦ (htraj_i j).1
  have hle := hmin (fun t j ↦ x₀ j - t) (fun _ _ ↦ -1) (constControlSystem_traj x₀)
    (by simp [hL_min])
  have hcost_eq : trajectoryCost L 1 (fun t j ↦ x₀ j - t) (fun _ _ ↦ (-1 : ℝ)) = 0 := by
    simp [trajectoryCost_def, hL_min]
  rw [hcost_eq] at hle
  have hnonneg : ∀ τ, 0 ≤ L (x τ) (π (x τ)) := fun τ ↦ hL_nonneg (x τ) (π (x τ))
  have hcost_zero : ∫ τ in Set.Icc (0 : ℝ) 1, L (x τ) (π (x τ)) = 0 :=
    le_antisymm (by simpa [trajectoryCost_def] using hle)
      (integral_nonneg_of_ae (Filter.Eventually.of_forall hnonneg))
  have hae_obj : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), L (x τ) (π (x τ)) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hnonneg) hint).mp hcost_zero
  have hae_u : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), π (x τ) i = -1 := by
    filter_upwards [hae_obj] with τ hτ
    exact hL_zero (x τ) (π (x τ)) hτ i
  have hderiv_within : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r ↦ x r i) (π (x s) i) (Set.Icc 0 1) s := fun s hs ↦ by
    have hmf := (htraj_i i).2 s hs
    have hdx_f : HasFDerivWithinAt (fun r ↦ x r i)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (f_const (π (x s) i) (x s i))) (Set.Icc 0 1) s :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hmf
    have hderiv_eq :
        ((1 : ℝ →L[ℝ] ℝ).smulRight (f_const (π (x s) i) (x s i))) (1 : ℝ) = π (x s) i := by
      change (1 : ℝ) * NormedSpace.fromTangentSpace (𝕜 := ℝ) (x s i)
          (f_const (π (x s) i) (x s i)) = π (x s) i
      dsimp only [f_const]
      rw [one_mul, fromTangentSpace_modelSpaceSmoothVectorField]
    exact hderiv_eq ▸ hdx_f.hasDerivWithinAt
  have hx_formula : ∀ t ∈ Set.Icc (0 : ℝ) 1, x t i = x₀ i - t := fun t ht ↦ by
    have hcont_t : ContinuousOn (fun r ↦ x r i) (Set.Icc 0 t) := fun s hs ↦
      ((htraj_i i).2 s (Set.Icc_subset_Icc_right ht.2 hs)).continuousWithinAt.mono
        (Set.Icc_subset_Icc_right ht.2)
    have hderiv_t : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt (fun r ↦ x r i) (π (x s) i) s :=
      fun s hs ↦ (hderiv_within s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    have hsub_t : Set.uIoc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le ht.1]
      exact Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)
    have hae_u_t : (fun τ ↦ π (x τ) i) =ᵐ[volume.restrict (Set.uIoc (0 : ℝ) t)]
        (fun _ ↦ (-1 : ℝ)) :=
      ae_mono (Measure.restrict_mono hsub_t le_rfl) hae_u
    have hint_t : IntervalIntegrable (fun s ↦ π (x s) i) volume 0 t :=
      (intervalIntegrable_const (c := (-1 : ℝ))).congr_ae hae_u_t.symm
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      ht.1 hcont_t hderiv_t hint_t
    have hint_val : (∫ s in (0 : ℝ)..t, π (x s) i) = -t := by
      rw [intervalIntegral.integral_congr_ae_restrict hae_u_t, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
      ring
    have hx0i : x 0 i = x₀ i := (htraj_i i).1
    rw [hftc, hx0i] at hint_val
    linarith
  have h0_pi : HasDerivWithinAt (fun r ↦ x r i) (π x₀ i) (Set.Icc 0 1) 0 := by
    have h := hderiv_within 0 ⟨le_rfl, zero_le_one⟩
    rwa [hx0] at h
  have h0_lin : HasDerivWithinAt (fun r : ℝ ↦ x₀ i - r) (π x₀ i) (Set.Icc 0 1) 0 :=
    h0_pi.congr (fun r hr ↦ (hx_formula r hr).symm) (by rw [(htraj_i i).1, sub_zero])
  have h0_neg : HasDerivWithinAt (fun r : ℝ ↦ x₀ i - r) (-1) (Set.Icc 0 1) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_sub (x₀ i)).hasDerivWithinAt
  exact (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv (Set.Icc 0 1)
    h0_lin h0_neg

/-- Unconditional non-degenerate `N = 2` joint-hypothesis witness for
`proposition_equivariant_problem_equivariant_retraction`: with constant control dynamics
`f_const u x = u`, `M = U = ℝ`, `G = Multiplicative ℝ`, trivial `G`-action on `U`, and the
`G`-invariant running cost `((x 0 - x 1) ^ 2 + 1) * ((u 0 + 1) ^ 2 + (u 1 + 1) ^ 2)`, the
retraction `h_U` and projection `embedOriginalInput ∘ h_U` are both `G`-equivariant, `f_const` is
`G`-equivariant, and the unique optimal policies `πStar` and `πHatStar` are `G`-equivariant and
nonzero. -/
theorem non_vacuity_equivariant_retraction_exp2 :
    let instTriv : MulAction (Multiplicative ℝ) ℝ :=
      { smul := fun _ u ↦ u
        one_smul := fun _ ↦ rfl
        mul_smul := fun _ _ _ ↦ rfl }
    let smulPiTriv : SMul (Multiplicative ℝ) (Fin 2 → ℝ) := ⟨fun g u i ↦ instTriv.smul g (u i)⟩
    let f_const : ControlSystem 𝓘(ℝ, ℝ) ℝ ℝ :=
      fun u ↦ modelSpaceSmoothVectorField (fun _ : ℝ ↦ u) contDiff_const
    let h_U :
        @extendedInputSubmodule ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
          instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const →ₗ[ℝ]
          ℝ :=
      { toFun := fun û ↦
          NormedSpace.fromTangentSpace (𝕜 := ℝ) 0 ((û : SmoothVectorField 𝓘(ℝ, ℝ) ℝ) 0)
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    let L : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ :=
      fun x u ↦ ((x 0 - x 1) ^ 2 + 1) * ((u 0 + 1) ^ 2 + (u 1 + 1) ^ 2)
    let πStar : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ _ ↦ -1
    let πHatStar : (Fin 2 → ℝ) →
        (Fin 2 → @extendedInputSubmodule ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
          instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const) :=
      fun _ _ ↦ @embedOriginalInput ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
        instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const (-1)
    Function.LeftInverse h_U
      (@embedOriginalInput ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
        instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const) ∧
    @IsEquivariant (Multiplicative ℝ)
      (@extendedInputSubmodule ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
        instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const)
      ℝ _ instTriv.toSMul
      (h_U :
        @extendedInputSubmodule ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
          instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const → ℝ) ∧
    IsEquivariant (Multiplicative ℝ)
      (@embedOriginalInput ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
        instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const ∘ h_U) ∧
    @IsEquivariant (Multiplicative ℝ) ℝ
      (@extendedInputSubmodule ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
        instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const)
      instTriv.toSMul _
      (@embedOriginalInput ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
        instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const) ∧
    @IsEquivariantDynamics ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
      instMulActionMultiplicativeReal
      instTriv.toSMul f_const ∧
    @IsInvariantObjective (Multiplicative ℝ) 2 ℝ ℝ
      instMulActionMultiplicativeReal.toSMul instTriv.toSMul L ∧
    IsOptimalControlPolicy 𝓘(ℝ, ℝ) f_const L 1 πStar ∧
    @IsOptimalLiftedPolicy ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
      instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal _ _
      2 f_const h_U L 1 πHatStar ∧
    (∀ (x : Fin 2 → ℝ) (i : Fin 2), h_U (πHatStar x i) = πStar x i) ∧
    (∀ π : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      IsOptimalControlPolicy 𝓘(ℝ, ℝ) f_const L 1 π → π = πStar) ∧
    (∀ πHat : (Fin 2 → ℝ) →
        (Fin 2 → @extendedInputSubmodule ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
          instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const),
      @IsOptimalLiftedPolicy ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
        instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal _ _
        2 f_const h_U L 1 πHat →
      πHat = πHatStar) ∧
    @IsEquivariant (Multiplicative ℝ) (Fin 2 → ℝ) (Fin 2 → ℝ) _ smulPiTriv πStar ∧
    IsEquivariant (Multiplicative ℝ) πHatStar ∧
    (πStar 0 ≠ 0 ∧ πHatStar 0 ≠ 0) := by
  intro instTriv smulPiTriv f_const h_U L πStar πHatStar
  have hsmul_const : ∀ (g : Multiplicative ℝ)
      (û : @extendedInputSubmodule ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
        instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const),
      g • û = û :=
    fun g û ↦ Subtype.ext ((@coe_smul_extendedInputSubmodule ℝ _ _ ℝ _ 𝓘(ℝ, ℝ)
      (Multiplicative ℝ) ℝ ℝ _ _ _ _ instMulActionMultiplicativeReal
      instContMDiffConstSMulMultiplicativeReal f_const g û).trans
      (pushforwardRep_constControlSystem g û.2))
  have hh_U : Function.LeftInverse h_U
      (@embedOriginalInput ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
        instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const) :=
    fun u ↦ by
      change NormedSpace.fromTangentSpace (𝕜 := ℝ) 0
        ((@embedOriginalInput ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
          instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const u :
          SmoothVectorField 𝓘(ℝ, ℝ) ℝ) 0) = u
      rw [@coe_embedOriginalInput ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
        instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal]
      exact fromTangentSpace_modelSpaceSmoothVectorField _ _ 0
  have hhU_eq : @IsEquivariant (Multiplicative ℝ)
      (@extendedInputSubmodule ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
        instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const)
      ℝ _ instTriv.toSMul
      (h_U :
        @extendedInputSubmodule ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
          instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const → ℝ) :=
    (@isEquivariant_iff (Multiplicative ℝ)
      (@extendedInputSubmodule ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
        instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const)
      ℝ _ instTriv.toSMul _).mpr
      fun g û ↦ by
        change h_U (g • û) = h_U û
        rw [hsmul_const g û]
  have hproj_eq : IsEquivariant (Multiplicative ℝ)
      (@embedOriginalInput ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
        instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const ∘ h_U) :=
    (isEquivariant_iff _ _).mpr fun g û ↦ by
      rw [Function.comp_apply, Function.comp_apply, hsmul_const g û]
      exact (hsmul_const g _).symm
  have hemb_eq : @IsEquivariant (Multiplicative ℝ) ℝ
      (@extendedInputSubmodule ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
        instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const)
      instTriv.toSMul _
      (@embedOriginalInput ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
        instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const) :=
    (@isEquivariant_iff (Multiplicative ℝ) ℝ
      (@extendedInputSubmodule ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
        instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const)
      instTriv.toSMul _ _).mpr
      fun g _ ↦ (hsmul_const g _).symm
  have hf_eq : @IsEquivariantDynamics ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
      instMulActionMultiplicativeReal
      instTriv.toSMul f_const := by
    refine (@isEquivariantDynamics_iff ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
      instMulActionMultiplicativeReal
      instTriv.toSMul f_const).mpr ⟨instContMDiffConstSMulMultiplicativeReal, fun g x u ↦ ?_⟩
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g • x)).injective
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) (g • x)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (g • ·) x (f_const u x)) =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (g • x) (f_const u (g • x))
    rw [mfderiv_multiplicativeReal_smul]
    dsimp only [f_const]
    rw [fromTangentSpace_modelSpaceSmoothVectorField, fromTangentSpace_modelSpaceSmoothVectorField]
  have hL : @IsInvariantObjective (Multiplicative ℝ) 2 ℝ ℝ
      instMulActionMultiplicativeReal.toSMul instTriv.toSMul L := by
    refine (@isInvariantObjective_iff (Multiplicative ℝ) 2 ℝ ℝ
      instMulActionMultiplicativeReal.toSMul instTriv.toSMul L).mpr fun g x u ↦ ?_
    dsimp only [L]
    have hx0 : @HSMul.hSMul (Multiplicative ℝ) ℝ ℝ
        (@instHSMul _ _ instMulActionMultiplicativeReal.toSMul) g (x 0) =
        Multiplicative.toAdd g + x 0 :=
      multiplicativeReal_smul_def g (x 0)
    have hx1 : @HSMul.hSMul (Multiplicative ℝ) ℝ ℝ
        (@instHSMul _ _ instMulActionMultiplicativeReal.toSMul) g (x 1) =
        Multiplicative.toAdd g + x 1 :=
      multiplicativeReal_smul_def g (x 1)
    have hsub : @HSMul.hSMul (Multiplicative ℝ) ℝ ℝ
        (@instHSMul _ _ instMulActionMultiplicativeReal.toSMul) g (x 0) -
        @HSMul.hSMul (Multiplicative ℝ) ℝ ℝ
          (@instHSMul _ _ instMulActionMultiplicativeReal.toSMul) g (x 1) = x 0 - x 1 := by
      rw [hx0, hx1]; ring
    change ((@HSMul.hSMul (Multiplicative ℝ) ℝ ℝ
        (@instHSMul _ _ instMulActionMultiplicativeReal.toSMul) g (x 0) -
        @HSMul.hSMul (Multiplicative ℝ) ℝ ℝ
          (@instHSMul _ _ instMulActionMultiplicativeReal.toSMul) g (x 1)) ^ 2 + 1) *
        ((u 0 + 1) ^ 2 + (u 1 + 1) ^ 2) =
      ((x 0 - x 1) ^ 2 + 1) * ((u 0 + 1) ^ 2 + (u 1 + 1) ^ 2)
    rw [hsub]
  have hL_nonneg : ∀ x u, 0 ≤ L x u := fun x u ↦ by dsimp only [L]; positivity
  have hL_zero : ∀ x u, L x u = 0 → ∀ i : Fin 2, u i = -1 := fun x u h i ↦ by
    dsimp only [L] at h
    have hxpos : 0 < (x 0 - x 1) ^ 2 + 1 := by positivity
    have hu0 : (u 0 + 1) ^ 2 + (u 1 + 1) ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left hxpos.ne'
    fin_cases i
    · have h0 : u 0 + 1 = 0 :=
        sq_eq_zero_iff.mp (by linarith [sq_nonneg (u 0 + 1), sq_nonneg (u 1 + 1)])
      exact eq_neg_of_add_eq_zero_left h0
    · have h1 : u 1 + 1 = 0 :=
        sq_eq_zero_iff.mp (by linarith [sq_nonneg (u 0 + 1), sq_nonneg (u 1 + 1)])
      exact eq_neg_of_add_eq_zero_left h1
  have hL_min : ∀ x, L x (fun _ ↦ -1) = 0 := fun x ↦ by dsimp only [L]; ring
  have hopt_orig : IsOptimalControlPolicy 𝓘(ℝ, ℝ) f_const L 1 πStar := by
    rw [isOptimalControlPolicy_iff]
    intro x₀
    have htraj : IsMultiRobotTrajectory 𝓘(ℝ, ℝ) f_const 1 x₀
        (fun t j ↦ x₀ j - t) (fun t ↦ πStar (fun j ↦ x₀ j - t)) :=
      constControlSystem_traj x₀
    have hzero : ∀ τ, L (fun j ↦ x₀ j - τ) (πStar (fun j ↦ x₀ j - τ)) = 0 :=
      fun τ ↦ hL_min (fun j ↦ x₀ j - τ)
    refine ⟨fun t j ↦ x₀ j - t, htraj, by simp [hzero], fun x' u' _ _ ↦ ?_⟩
    have hcost0 : trajectoryCost L 1 (fun t j ↦ x₀ j - t)
        (fun t ↦ πStar (fun j ↦ x₀ j - t)) = 0 := by
      simp [trajectoryCost_def, hzero]
    rw [hcost0, trajectoryCost_def]
    exact integral_nonneg_of_ae (Filter.Eventually.of_forall fun τ ↦ hL_nonneg (x' τ) (u' τ))
  have hopt_lift :
      @IsOptimalLiftedPolicy ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
        instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal _ _
        2 f_const h_U L 1 πHatStar :=
    ((@proposition_equivariant_problem_equivalence ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ
      _ _ _ _ instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal _ _
      2 f_const h_U hh_U L 1).2.1 πStar).mp hopt_orig
  have huniq_orig : ∀ π : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      IsOptimalControlPolicy 𝓘(ℝ, ℝ) f_const L 1 π → π = πStar := fun π hopt ↦
    constControlSystem_unique_optimal L hL_nonneg hL_zero hL_min hopt
  have huniq_lift : ∀ πHat : (Fin 2 → ℝ) →
      (Fin 2 → @extendedInputSubmodule ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
        instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const),
      @IsOptimalLiftedPolicy ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
        instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal _ _
        2 f_const h_U L 1 πHat →
      πHat = πHatStar := by
    intro πHat hopt_hat
    have hopt_p := ((@proposition_equivariant_problem_equivalence ℝ _ _ ℝ _ 𝓘(ℝ, ℝ)
      (Multiplicative ℝ) ℝ ℝ _ _ _ _ instMulActionMultiplicativeReal
      instContMDiffConstSMulMultiplicativeReal _ _ 2 f_const h_U hh_U L 1).1 πHat).mp hopt_hat
    have hpi_eq := huniq_orig _ hopt_p
    funext x i
    have hi : h_U (πHat x i) = -1 := congrFun (congrFun hpi_eq x) i
    have h_eq := constControlSystem_eq_embed (πHat x i)
    change πHat x i = @embedOriginalInput ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
      instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const
      (h_U (πHat x i)) at h_eq
    rw [h_eq, hi]
  refine ⟨hh_U, hhU_eq, hproj_eq, hemb_eq, hf_eq, hL, hopt_orig, hopt_lift, fun _ _ ↦ hh_U (-1),
    huniq_orig, huniq_lift, ?_, ?_, ?_, ?_⟩
  · exact (@isEquivariant_iff (Multiplicative ℝ) (Fin 2 → ℝ) (Fin 2 → ℝ) _ smulPiTriv πStar).mpr
      fun _ _ ↦ rfl
  · refine (isEquivariant_iff _ _).mpr fun g x ↦ funext fun i ↦ ?_
    change πHatStar x i = g • πHatStar x i
    exact (hsmul_const g _).symm
  · intro h0
    have h := congrFun h0 0
    change (-1 : ℝ) = 0 at h
    linarith
  · intro h0
    have h := congrArg
      (fun p : Fin 2 →
          @extendedInputSubmodule ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
            instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const ↦
        h_U (p 0))
      h0
    rw [Pi.zero_apply, h_U.map_zero] at h
    change h_U (@embedOriginalInput ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
      instMulActionMultiplicativeReal instContMDiffConstSMulMultiplicativeReal f_const (-1)) = 0
      at h
    rw [hh_U (-1)] at h
    linarith

end RepairedProposition1

end Papers.arxiv_2501_01136

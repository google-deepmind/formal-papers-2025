module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Yan, "Coherence and Transients in
   Nonlocally Coupled Dissipative Kicked Rotors", arXiv:2506.10828 (v2),
   https://arxiv.org/abs/2506.10828, DOI: https://doi.org/10.1103/652d-6vhw. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Nonlocally Coupled Dissipative Kicked Rotors and Chebyshev Maps

Formalizes the dynamical system definitions and basic invariant/reduction properties from
Jin Yan, *Coherence and Transients in Nonlocally Coupled Dissipative Kicked Rotors*,
`arXiv:2506.10828v2` (Section II and Appendix C).

## Main declarations

- `Papers.arxiv_2506_10828.coupledRotorLiftStep`: one discrete time step on the lifted space
  `(Fin N → ℝ) × (Fin N → ℝ)`.
- `Papers.arxiv_2506_10828.coupledRotorStep`: induced discrete-time map on the cylindrical
  phase space `Fin N → ℝ × AddCircle (2 * Real.pi)`.
- `Papers.arxiv_2506_10828.coupledRotorStep_zero`: invariance of the zero synchronized state.
- `Papers.arxiv_2506_10828.singleRotorLiftStep_gamma_zero`,
  `Papers.arxiv_2506_10828.singleRotorLiftStep_gamma_one`: reduction to the Arnold circle
  map at `γ = 0` and the Chirikov standard map at `γ = 1`.
- `Papers.arxiv_2506_10828.singleRotorFixedPoint_isFixedPoint`: single-rotor fixed points at
  momentum levels `p* = 2 * n * π`.
- `Papers.arxiv_2506_10828.singleRotorStep_periodic_of_coupledRotorStep_iterate_const`:
  synchronized period-`τ` reduction on the cylindrical phase space `ℝ × AddCircle (2 * Real.pi)`.
- `Papers.arxiv_2506_10828.coupledChebyshevStep`: nonlocally coupled Chebyshev map system
  and polynomial formulas for `T 2`, `T 3`, `T 4`.

## Source correspondence

- `nonlocal_ckr_PRE_final.tex`, Section II (`Eq. (1)`, lines 46–62), Section III.A (lines 78–107),
  Section III.B (line 139), Section IV (`Fig. 5` caption, line 191), and Appendix C (lines
  320–337).

## Formalization Notes

- **Coupled Chebyshev update (`Appendix C`, `nonlocal_ckr_PRE_final.tex:320-337`)**: the source
  defines `T_n(x) = cos(n arccos x)` and refers to `Eq. (1)` and coupled logistic maps without
  printing the explicit coupled update formula; `coupledChebyshevStep` adopts the standard
  diffusive-output coupled-map-lattice update `T_n(x_j) + (K / (2 * Pc)) * ∑ (T_n(x_{j±m}) -
  T_n(x_j))`, which preserves `[-1, 1]^N` for `K ∈ [0, 1]`.
- **Synchronized period-`τ` reduction (`Section III.B`, `nonlocal_ckr_PRE_final.tex:139`)**:
  formalized both on the lifted space `(Fin N → ℝ) × (Fin N → ℝ)` and on the cylindrical phase
  space `Fin N → ℝ × AddCircle (2 * Real.pi)`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_10828

open Real

section KickedRotor

/-- Nonlocal diffusive sine-coupling sum at site `j : Fin N` with coupling range `Pc`:
`∑ m ∈ {1, ..., Pc}, (sin (θ (j + m) - θ j) + sin (θ (j - m) - θ j))`. -/
@[expose] noncomputable def nonlocalSineSum {N : ℕ} [NeZero N] (Pc : ℕ)
    (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  ∑ m ∈ Finset.Icc 1 Pc,
    (Real.sin (θ (j + Fin.ofNat N m) - θ j) + Real.sin (θ (j - Fin.ofNat N m) - θ j))

theorem nonlocalSineSum_def {N : ℕ} [NeZero N] (Pc : ℕ) (θ : Fin N → ℝ) (j : Fin N) :
    nonlocalSineSum Pc θ j =
      ∑ m ∈ Finset.Icc 1 Pc,
        (Real.sin (θ (j + Fin.ofNat N m) - θ j) + Real.sin (θ (j - Fin.ofNat N m) - θ j)) :=
  rfl

@[simp]
theorem nonlocalSineSum_zero {N : ℕ} [NeZero N] (Pc : ℕ) (j : Fin N) :
    nonlocalSineSum Pc (0 : Fin N → ℝ) j = 0 := by
  simp [nonlocalSineSum_def]

@[simp]
theorem nonlocalSineSum_const {N : ℕ} [NeZero N] (Pc : ℕ) (c : ℝ) (j : Fin N) :
    nonlocalSineSum Pc (fun _ ↦ c) j = 0 := by
  simp [nonlocalSineSum_def]

private lemma nonlocalSineSum_periodic {N : ℕ} [NeZero N] (Pc : ℕ) (θ : Fin N → ℝ)
    (k : Fin N → ℤ) (j : Fin N) :
    nonlocalSineSum Pc (fun i ↦ θ i + (k i : ℝ) * (2 * Real.pi)) j =
      nonlocalSineSum Pc θ j := by
  simp only [nonlocalSineSum_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 :
      θ (j + Fin.ofNat N m) + (k (j + Fin.ofNat N m) : ℝ) * (2 * Real.pi) -
        (θ j + (k j : ℝ) * (2 * Real.pi)) =
      (θ (j + Fin.ofNat N m) - θ j) +
        ((k (j + Fin.ofNat N m) - k j : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  have h2 :
      θ (j - Fin.ofNat N m) + (k (j - Fin.ofNat N m) : ℝ) * (2 * Real.pi) -
        (θ j + (k j : ℝ) * (2 * Real.pi)) =
      (θ (j - Fin.ofNat N m) - θ j) +
        ((k (j - Fin.ofNat N m) - k j : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [h1, h2, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- One discrete time step of `N` nonlocally coupled dissipative kicked rotors on the lifted
phase space `(Fin N → ℝ) × (Fin N → ℝ)` with periodic boundary conditions. -/
@[expose] noncomputable def coupledRotorLiftStep {N : ℕ} [NeZero N] (γ K₀ K : ℝ) (Pc : ℕ)
    (state : (Fin N → ℝ) × (Fin N → ℝ)) : (Fin N → ℝ) × (Fin N → ℝ) :=
  let p := state.1
  let θ := state.2
  let p' : Fin N → ℝ := fun j ↦
    γ * p j - K₀ * Real.sin (θ j) + (K / (2 * (Pc : ℝ))) * nonlocalSineSum Pc θ j
  (p', fun j ↦ θ j + p' j)

theorem coupledRotorLiftStep_def {N : ℕ} [NeZero N] (γ K₀ K : ℝ) (Pc : ℕ)
    (p θ : Fin N → ℝ) :
    coupledRotorLiftStep γ K₀ K Pc (p, θ) =
      (fun j ↦ γ * p j - K₀ * Real.sin (θ j) + (K / (2 * (Pc : ℝ))) * nonlocalSineSum Pc θ j,
       fun j ↦ θ j +
         (γ * p j - K₀ * Real.sin (θ j) + (K / (2 * (Pc : ℝ))) * nonlocalSineSum Pc θ j)) :=
  rfl

@[simp]
theorem coupledRotorLiftStep_fst {N : ℕ} [NeZero N] (γ K₀ K : ℝ) (Pc : ℕ)
    (p θ : Fin N → ℝ) (j : Fin N) :
    (coupledRotorLiftStep γ K₀ K Pc (p, θ)).1 j =
      γ * p j - K₀ * Real.sin (θ j) + (K / (2 * (Pc : ℝ))) * nonlocalSineSum Pc θ j :=
  rfl

@[simp]
theorem coupledRotorLiftStep_snd {N : ℕ} [NeZero N] (γ K₀ K : ℝ) (Pc : ℕ)
    (p θ : Fin N → ℝ) (j : Fin N) :
    (coupledRotorLiftStep γ K₀ K Pc (p, θ)).2 j =
      θ j + (coupledRotorLiftStep γ K₀ K Pc (p, θ)).1 j :=
  rfl

/-- Discrete-time orbit `t ↦ coupledRotorLiftStep^[t] state` on the lifted phase space. -/
@[expose] noncomputable def coupledRotorLiftIterate {N : ℕ} [NeZero N] (γ K₀ K : ℝ) (Pc : ℕ)
    (t : ℕ) (state : (Fin N → ℝ) × (Fin N → ℝ)) : (Fin N → ℝ) × (Fin N → ℝ) :=
  (coupledRotorLiftStep γ K₀ K Pc)^[t] state

theorem coupledRotorLiftIterate_def {N : ℕ} [NeZero N] (γ K₀ K : ℝ) (Pc : ℕ) (t : ℕ)
    (state : (Fin N → ℝ) × (Fin N → ℝ)) :
    coupledRotorLiftIterate γ K₀ K Pc t state = (coupledRotorLiftStep γ K₀ K Pc)^[t] state :=
  rfl

/-- The zero synchronized state `(0, 0)` is a fixed point of the lifted coupled rotor map. -/
@[simp]
theorem coupledRotorLiftStep_zero {N : ℕ} [NeZero N] (γ K₀ K : ℝ) (Pc : ℕ) :
    coupledRotorLiftStep γ K₀ K Pc ((0 : Fin N → ℝ), (0 : Fin N → ℝ)) = (0, 0) := by
  ext j <;> simp

private lemma coe_add_zsmul_addCircle (x : ℝ) (m : ℤ) :
    ((x + m • (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) =
      (x : AddCircle (2 * Real.pi)) := by
  rw [QuotientAddGroup.eq]
  have hsub : -(x + m • (2 * Real.pi)) + x = (-m) • (2 * Real.pi) := by
    rw [neg_smul]
    abel
  rw [hsub]
  exact AddSubgroup.zsmul_mem_zmultiples (2 * Real.pi) (-m)

private lemma coupledRotorLiftStep_periodic {N : ℕ} [NeZero N] (γ K₀ K : ℝ) (Pc : ℕ)
    (p θ : Fin N → ℝ) (k : Fin N → ℤ) :
    (coupledRotorLiftStep γ K₀ K Pc
        (p, fun j ↦ θ j + (k j : ℝ) * (2 * Real.pi))).1 =
      (coupledRotorLiftStep γ K₀ K Pc (p, θ)).1 ∧
    ∀ j : Fin N,
      ((coupledRotorLiftStep γ K₀ K Pc
          (p, fun i ↦ θ i + (k i : ℝ) * (2 * Real.pi))).2 j : AddCircle (2 * Real.pi)) =
        ((coupledRotorLiftStep γ K₀ K Pc (p, θ)).2 j : AddCircle (2 * Real.pi)) := by
  have hp :
      (coupledRotorLiftStep γ K₀ K Pc
          (p, fun j ↦ θ j + (k j : ℝ) * (2 * Real.pi))).1 =
        (coupledRotorLiftStep γ K₀ K Pc (p, θ)).1 := by
    ext j
    simp only [coupledRotorLiftStep_fst, sin_add_int_mul_two_pi, nonlocalSineSum_periodic]
  refine ⟨hp, fun j ↦ ?_⟩
  simp only [coupledRotorLiftStep_snd]
  rw [congrFun hp j]
  have hdiff :
      θ j + (k j : ℝ) * (2 * Real.pi) + (coupledRotorLiftStep γ K₀ K Pc (p, θ)).1 j =
        (θ j + (coupledRotorLiftStep γ K₀ K Pc (p, θ)).1 j) +
          k j • (2 * Real.pi) := by
    rw [zsmul_eq_mul]
    ring
  rw [hdiff, coe_add_zsmul_addCircle]

/-- Quotient projection from lifted coordinates `(Fin N → ℝ) × (Fin N → ℝ)` to the cylindrical
phase space `Fin N → ℝ × AddCircle (2 * Real.pi)`. -/
@[expose] noncomputable def toCylinderState {N : ℕ} (state : (Fin N → ℝ) × (Fin N → ℝ)) :
    Fin N → ℝ × AddCircle (2 * Real.pi) :=
  fun j ↦ (state.1 j, (state.2 j : AddCircle (2 * Real.pi)))

theorem toCylinderState_def {N : ℕ} (state : (Fin N → ℝ) × (Fin N → ℝ)) :
    toCylinderState state = fun j ↦ (state.1 j, (state.2 j : AddCircle (2 * Real.pi))) :=
  rfl

/-- One discrete time step on the cylindrical phase space `Fin N → ℝ × AddCircle (2 * Real.pi)`,
obtained by descending `coupledRotorLiftStep` modulo `2 * π` in each angle coordinate. -/
noncomputable def coupledRotorStep {N : ℕ} [NeZero N] (γ K₀ K : ℝ) (Pc : ℕ)
    (x : Fin N → ℝ × AddCircle (2 * Real.pi)) : Fin N → ℝ × AddCircle (2 * Real.pi) :=
  toCylinderState
    (coupledRotorLiftStep γ K₀ K Pc (fun j ↦ (x j).1, fun j ↦ Quotient.out (x j).2))

/-- The cylindrical step commutes with the projection `toCylinderState`. -/
theorem coupledRotorStep_toCylinderState {N : ℕ} [NeZero N] (γ K₀ K : ℝ) (Pc : ℕ)
    (p θ : Fin N → ℝ) :
    coupledRotorStep γ K₀ K Pc (toCylinderState (p, θ)) =
      toCylinderState (coupledRotorLiftStep γ K₀ K Pc (p, θ)) := by
  have hk : ∀ j : Fin N, ∃ m : ℤ,
      Quotient.out ((θ j : AddCircle (2 * Real.pi))) = θ j + (m : ℝ) * (2 * Real.pi) := by
    intro j
    have hq :
        ((Quotient.out (θ j : AddCircle (2 * Real.pi)) : ℝ) : AddCircle (2 * Real.pi)) =
          (θ j : AddCircle (2 * Real.pi)) :=
      Quotient.out_eq _
    rw [QuotientAddGroup.eq] at hq
    rcases AddSubgroup.mem_zmultiples_iff.mp hq with ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    rw [zsmul_eq_mul] at hm
    push_cast
    linarith
  choose k hk_eq using hk
  have hper := coupledRotorLiftStep_periodic γ K₀ K Pc p θ k
  unfold coupledRotorStep toCylinderState
  ext j
  · dsimp only
    have hfun : (fun i ↦ Quotient.out ((θ i : AddCircle (2 * Real.pi)))) =
        fun i ↦ θ i + (k i : ℝ) * (2 * Real.pi) := funext hk_eq
    rw [hfun]
    exact congrFun hper.1 j
  · dsimp only
    have hfun : (fun i ↦ Quotient.out ((θ i : AddCircle (2 * Real.pi)))) =
        fun i ↦ θ i + (k i : ℝ) * (2 * Real.pi) := funext hk_eq
    rw [hfun]
    exact hper.2 j

/-- The zero synchronized state is a fixed point on the cylindrical phase space. -/
@[simp]
theorem coupledRotorStep_zero {N : ℕ} [NeZero N] (γ K₀ K : ℝ) (Pc : ℕ) :
    coupledRotorStep γ K₀ K Pc (0 : Fin N → ℝ × AddCircle (2 * Real.pi)) = 0 := by
  have h0 : (0 : Fin N → ℝ × AddCircle (2 * Real.pi)) =
      toCylinderState ((0 : Fin N → ℝ), (0 : Fin N → ℝ)) := by
    ext j <;> simp [toCylinderState]
  rw [h0, coupledRotorStep_toCylinderState, coupledRotorLiftStep_zero]

/-- Single-site lifted dissipative kicked rotor map `(p, θ) ↦ (p', θ + p')`. -/
@[expose] noncomputable def singleRotorLiftStep (γ K₀ : ℝ) (state : ℝ × ℝ) : ℝ × ℝ :=
  let p' := γ * state.1 - K₀ * Real.sin state.2
  (p', state.2 + p')

theorem singleRotorLiftStep_def (γ K₀ p θ : ℝ) :
    singleRotorLiftStep γ K₀ (p, θ) =
      (γ * p - K₀ * Real.sin θ, θ + (γ * p - K₀ * Real.sin θ)) :=
  rfl

/-- When `K = 0` (uncoupled rotors), each site evolves independently under `singleRotorLiftStep`. -/
theorem coupledRotorLiftStep_uncoupled {N : ℕ} [NeZero N] (γ K₀ : ℝ) (Pc : ℕ)
    (p θ : Fin N → ℝ) (j : Fin N) :
    ((coupledRotorLiftStep γ K₀ 0 Pc (p, θ)).1 j,
     (coupledRotorLiftStep γ K₀ 0 Pc (p, θ)).2 j) =
      singleRotorLiftStep γ K₀ (p j, θ j) := by
  simp [coupledRotorLiftStep_def, singleRotorLiftStep_def]

/-- At `γ = 0`, the single dissipative kicked rotor reduces to the one-dimensional Arnold
circle map `θ ↦ θ - K₀ * sin θ` (with `p' = -K₀ * sin θ`). -/
theorem singleRotorLiftStep_gamma_zero (K₀ p θ : ℝ) :
    singleRotorLiftStep 0 K₀ (p, θ) = (-K₀ * Real.sin θ, θ - K₀ * Real.sin θ) := by
  simp [singleRotorLiftStep_def, sub_eq_add_neg]

/-- At `γ = 1`, the single dissipative kicked rotor becomes the Chirikov standard map. -/
theorem singleRotorLiftStep_gamma_one (K₀ p θ : ℝ) :
    singleRotorLiftStep 1 K₀ (p, θ) = (p - K₀ * Real.sin θ, θ + (p - K₀ * Real.sin θ)) := by
  simp [singleRotorLiftStep_def]

/-- Characterization of single-rotor fixed points modulo `2 * π`: `p* = 2 * n * π` for some
`n : ℤ` and `K₀ * sin θ* = -(1 - γ) * p*`. -/
theorem isFixedPoint_singleRotorLiftStep_mod_two_pi_iff (γ K₀ p θ : ℝ) :
    ((singleRotorLiftStep γ K₀ (p, θ)).1 = p ∧
      ∃ n : ℤ, (singleRotorLiftStep γ K₀ (p, θ)).2 - θ = (n : ℝ) * (2 * Real.pi)) ↔
    ∃ n : ℤ, p = (n : ℝ) * (2 * Real.pi) ∧ K₀ * Real.sin θ = -(1 - γ) * p := by
  simp only [singleRotorLiftStep_def, add_sub_cancel_left]
  constructor
  · rintro ⟨hp, n, hn⟩
    refine ⟨n, ?_, ?_⟩
    · linarith
    · linarith
  · rintro ⟨n, hp, hsin⟩
    refine ⟨?_, n, ?_⟩
    · linarith
    · linarith

/-- Explicit fixed point `(p*, θ*) = (2 * n * π, arcsin (-(1 - γ) * p* / K₀))` of the single
dissipative kicked rotor whenever `K₀ ≠ 0` and `|-(1 - γ) * (2 * n * π) / K₀| ≤ 1`. -/
noncomputable def singleRotorFixedPoint (γ K₀ : ℝ) (n : ℤ) : ℝ × ℝ :=
  let pStar := (n : ℝ) * (2 * Real.pi)
  (pStar, Real.arcsin (-(1 - γ) * pStar / K₀))

theorem singleRotorFixedPoint_isFixedPoint {γ K₀ : ℝ} (hK₀ : K₀ ≠ 0) (n : ℤ)
    (hbound : |-(1 - γ) * ((n : ℝ) * (2 * Real.pi)) / K₀| ≤ 1) :
    let pt := singleRotorFixedPoint γ K₀ n
    (singleRotorLiftStep γ K₀ pt).1 = pt.1 ∧
      (singleRotorLiftStep γ K₀ pt).2 - pt.2 = (n : ℝ) * (2 * Real.pi) := by
  dsimp only [singleRotorFixedPoint, singleRotorLiftStep_def]
  rw [abs_le] at hbound
  rw [Real.sin_arcsin hbound.1 hbound.2, mul_div_cancel₀ _ hK₀]
  constructor <;> ring

/-- Single-rotor step induced on the cylinder `ℝ × AddCircle (2 * Real.pi)` (Section II). -/
noncomputable def singleRotorStep (γ K₀ : ℝ) (x : ℝ × AddCircle (2 * Real.pi)) :
    ℝ × AddCircle (2 * Real.pi) :=
  let lift := singleRotorLiftStep γ K₀ (x.1, Quotient.out x.2)
  (lift.1, (lift.2 : AddCircle (2 * Real.pi)))

/-- On the cylinder `ℝ × AddCircle (2 * Real.pi)`, `(p, (θ : AddCircle (2 * Real.pi)))` is a fixed
point of `singleRotorStep` iff `p = 2 * n * π` for some `n : ℤ` and `K₀ * sin θ = -(1 - γ) * p`. -/
theorem isFixedPoint_singleRotorStep_iff (γ K₀ p θ : ℝ) :
    singleRotorStep γ K₀ (p, (θ : AddCircle (2 * Real.pi))) =
        (p, (θ : AddCircle (2 * Real.pi))) ↔
      ∃ n : ℤ, p = (n : ℝ) * (2 * Real.pi) ∧ K₀ * Real.sin θ = -(1 - γ) * p := by
  have hq :
      ((Quotient.out (θ : AddCircle (2 * Real.pi)) : ℝ) : AddCircle (2 * Real.pi)) =
        (θ : AddCircle (2 * Real.pi)) :=
    Quotient.out_eq _
  rw [QuotientAddGroup.eq] at hq
  rcases AddSubgroup.mem_zmultiples_iff.mp hq with ⟨m, hm⟩
  rw [zsmul_eq_mul] at hm
  have hout : Quotient.out (θ : AddCircle (2 * Real.pi)) = θ + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    linarith
  have hsin : Real.sin (Quotient.out (θ : AddCircle (2 * Real.pi))) = Real.sin θ := by
    rw [hout, Real.sin_add_int_mul_two_pi]
  have hlift : singleRotorStep γ K₀ (p, (θ : AddCircle (2 * Real.pi))) =
      (γ * p - K₀ * Real.sin θ,
       ((θ + (γ * p - K₀ * Real.sin θ) : ℝ) : AddCircle (2 * Real.pi))) := by
    unfold singleRotorStep
    rw [singleRotorLiftStep_def, hsin]
    ext
    · rfl
    · dsimp only
      have harg :
          Quotient.out (θ : AddCircle (2 * Real.pi)) + (γ * p - K₀ * Real.sin θ) =
            (θ + (γ * p - K₀ * Real.sin θ)) + (-m) • (2 * Real.pi) := by
        rw [hout, zsmul_eq_mul]
        push_cast
        ring
      rw [harg, coe_add_zsmul_addCircle]
  rw [hlift, Prod.mk.injEq, QuotientAddGroup.eq]
  simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
  constructor
  · rintro ⟨hp, n, hn⟩
    have hdiff : γ * p - K₀ * Real.sin θ = -(n : ℝ) * (2 * Real.pi) := by
      have : -(θ + (γ * p - K₀ * Real.sin θ)) + θ = -(γ * p - K₀ * Real.sin θ) := by ring
      linarith
    refine ⟨-n, ?_, ?_⟩
    · push_cast
      linarith
    · linarith
  · rintro ⟨n, hp, hsin0⟩
    refine ⟨by linarith, -n, ?_⟩
    push_cast
    linarith

/-- Concrete cylinder fixed point witness: `toCylinderState` of `(singleRotorFixedPoint, ...)`
is a fixed point of `singleRotorStep` whenever `K₀ ≠ 0` and `|-(1 - γ) * (2nπ) / K₀| ≤ 1`. -/
theorem singleRotorStep_fixedPoint {γ K₀ : ℝ} (hK₀ : K₀ ≠ 0) (n : ℤ)
    (hbound : |-(1 - γ) * ((n : ℝ) * (2 * Real.pi)) / K₀| ≤ 1) :
    let pt := singleRotorFixedPoint γ K₀ n
    singleRotorStep γ K₀ (pt.1, (pt.2 : AddCircle (2 * Real.pi))) =
      (pt.1, (pt.2 : AddCircle (2 * Real.pi))) := by
  dsimp only [singleRotorFixedPoint]
  rw [isFixedPoint_singleRotorStep_iff]
  refine ⟨n, rfl, ?_⟩
  rw [abs_le] at hbound
  rw [Real.sin_arcsin hbound.1 hbound.2, mul_div_cancel₀ _ hK₀]

/-- Synchronized configurations `(fun _ ↦ p, fun _ ↦ θ)` remain synchronized under
`coupledRotorLiftStep`, with each site evolving by the single-rotor map
`singleRotorLiftStep γ K₀ (p, θ)` (Section III.B Layer-II remark, line 139). -/
theorem coupledRotorLiftStep_const {N : ℕ} [NeZero N] (γ K₀ K : ℝ) (Pc : ℕ) (p θ : ℝ) :
    coupledRotorLiftStep (N := N) γ K₀ K Pc (fun _ ↦ p, fun _ ↦ θ) =
      (fun _ ↦ (singleRotorLiftStep γ K₀ (p, θ)).1,
       fun _ ↦ (singleRotorLiftStep γ K₀ (p, θ)).2) := by
  ext j <;> simp [coupledRotorLiftStep_def, singleRotorLiftStep_def]

/-- Iterating `coupledRotorLiftStep` from a synchronized initial state reduces to iterating
`singleRotorLiftStep` sitewise (Section III.B Layer-II remark, line 139). -/
theorem coupledRotorLiftIterate_const {N : ℕ} [NeZero N] (γ K₀ K : ℝ) (Pc : ℕ) (t : ℕ)
    (p θ : ℝ) :
    coupledRotorLiftIterate (N := N) γ K₀ K Pc t (fun _ ↦ p, fun _ ↦ θ) =
      (fun _ ↦ ((singleRotorLiftStep γ K₀)^[t] (p, θ)).1,
       fun _ ↦ ((singleRotorLiftStep γ K₀)^[t] (p, θ)).2) := by
  induction t generalizing p θ with
  | zero =>
    simp [coupledRotorLiftIterate_def]
  | succ n ih =>
    rw [coupledRotorLiftIterate_def, Function.iterate_succ_apply, coupledRotorLiftStep_const,
      ← coupledRotorLiftIterate_def, ih]
    simp [Function.iterate_succ_apply]

/-- A synchronized trajectory of `coupledRotorLiftStep` with temporal period `τ` yields a
period-`τ` trajectory of the single-rotor map `singleRotorLiftStep`. -/
theorem singleRotor_periodic_of_coupledRotorLiftIterate_const {N : ℕ} [NeZero N] (γ K₀ K : ℝ)
    (Pc τ : ℕ) (p θ : ℝ)
    (hper : coupledRotorLiftIterate (N := N) γ K₀ K Pc τ (fun _ ↦ p, fun _ ↦ θ) =
      (fun _ ↦ p, fun _ ↦ θ)) :
    (singleRotorLiftStep γ K₀)^[τ] (p, θ) = (p, θ) := by
  rw [coupledRotorLiftIterate_const] at hper
  have h1 : (((singleRotorLiftStep γ K₀)^[τ] (p, θ)).1) = p :=
    congrFun (congrArg Prod.fst hper) 0
  have h2 : (((singleRotorLiftStep γ K₀)^[τ] (p, θ)).2) = θ :=
    congrFun (congrArg Prod.snd hper) 0
  exact Prod.ext h1 h2

/-- On the cylindrical phase space `Fin N → ℝ × AddCircle (2 * Real.pi)`, synchronized
configurations `fun _ ↦ x` remain synchronized and evolve by `singleRotorStep γ K₀ x`
(Section II `Eq. (1)` and Section III.B Layer-II remark, line 139). -/
theorem coupledRotorStep_const {N : ℕ} [NeZero N] (γ K₀ K : ℝ) (Pc : ℕ)
    (x : ℝ × AddCircle (2 * Real.pi)) :
    coupledRotorStep (N := N) γ K₀ K Pc (fun _ ↦ x) = fun _ ↦ singleRotorStep γ K₀ x := by
  unfold coupledRotorStep singleRotorStep toCylinderState
  rw [coupledRotorLiftStep_const]

/-- Iterating `coupledRotorStep` on the cylindrical phase space from a synchronized initial state
reduces to iterating `singleRotorStep` sitewise (Section III.B Layer-II remark, line 139). -/
theorem coupledRotorStep_iterate_const {N : ℕ} [NeZero N] (γ K₀ K : ℝ) (Pc t : ℕ)
    (x : ℝ × AddCircle (2 * Real.pi)) :
    (coupledRotorStep (N := N) γ K₀ K Pc)^[t] (fun _ ↦ x) =
      fun _ ↦ (singleRotorStep γ K₀)^[t] x := by
  induction t generalizing x with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, coupledRotorStep_const, ih, Function.iterate_succ_apply]

/-- A synchronized trajectory on the cylindrical phase space `Fin N → ℝ × AddCircle (2 * Real.pi)`
with temporal period `τ` reduces to a period-`τ` trajectory of `singleRotorStep` modulo `2 * π`
(Section III.B Layer-II remark, line 139). -/
theorem singleRotorStep_periodic_of_coupledRotorStep_iterate_const {N : ℕ} [NeZero N]
    (γ K₀ K : ℝ) (Pc τ : ℕ) (x : ℝ × AddCircle (2 * Real.pi))
    (hper : (coupledRotorStep (N := N) γ K₀ K Pc)^[τ] (fun _ ↦ x) = fun _ ↦ x) :
    (singleRotorStep γ K₀)^[τ] x = x := by
  rw [coupledRotorStep_iterate_const] at hper
  exact congrFun hper 0

/-- Concrete fixed-point family witness at `(γ, K₀) = (0.8, 2)` (Section III.A, line 81):
`n = 0, ±1` give fixed points at momentum levels `p* = 0, ±2π` since
`|-(1 - 0.8) * (2 * π) / 2| = π / 5 ≤ 1`. -/
theorem paper_fixedPoints_eight_tenths_two :
    ∀ n : ℤ, -1 ≤ n → n ≤ 1 →
      let pt := singleRotorFixedPoint (4 / 5) 2 n
      (singleRotorLiftStep (4 / 5) 2 pt).1 = pt.1 ∧
        (singleRotorLiftStep (4 / 5) 2 pt).2 - pt.2 = (n : ℝ) * (2 * Real.pi) := by
  intro n hn1 hn2
  refine singleRotorFixedPoint_isFixedPoint (by norm_num) n ?_
  have hpi : |Real.pi| < 4 := by
    rw [abs_of_pos Real.pi_pos]
    exact Real.pi_lt_four
  have hn_abs : |(n : ℝ)| ≤ 1 := by
    rcases (show n = -1 ∨ n = 0 ∨ n = 1 by omega) with rfl | rfl | rfl <;> norm_num
  have heq :
      |-(1 - (4 / 5 : ℝ)) * ((n : ℝ) * (2 * Real.pi)) / 2| =
        |(n : ℝ)| * Real.pi / 5 := by
    rw [show -(1 - (4 / 5 : ℝ)) * ((n : ℝ) * (2 * Real.pi)) / 2 =
        -((n : ℝ) * Real.pi / 5) by ring, abs_neg, abs_div, abs_mul,
      abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  rw [heq]
  nlinarith [Real.pi_pos, Real.pi_lt_four]

/-- Concrete fixed-point witness at `(γ, K₀) = (0.8, 6.6)` and level `n = 5` (`p* = 10π`,
`Fig. 5` caption in Section IV, line 191). -/
theorem paper_fixedPoint_ten_pi_six_six :
    let pt := singleRotorFixedPoint (4 / 5) (33 / 5) 5
    (singleRotorLiftStep (4 / 5) (33 / 5) pt).1 = pt.1 ∧
      (singleRotorLiftStep (4 / 5) (33 / 5) pt).2 - pt.2 = 10 * Real.pi := by
  have hbound : |-(1 - (4 / 5 : ℝ)) * (((5 : ℤ) : ℝ) * (2 * Real.pi)) / (33 / 5)| ≤ 1 := by
    have heq : -(1 - (4 / 5 : ℝ)) * (((5 : ℤ) : ℝ) * (2 * Real.pi)) / (33 / 5) =
        -(10 * Real.pi / 33) := by
      norm_num
      ring
    rw [heq, abs_neg, abs_of_pos (by positivity)]
    linarith [Real.pi_lt_d2]
  have h := singleRotorFixedPoint_isFixedPoint (γ := 4 / 5) (K₀ := 33 / 5) (by norm_num) 5 hbound
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  norm_num at h2
  linarith

end KickedRotor

section ChebyshevMaps

/-- The `n`-th Chebyshev polynomial of the first kind evaluated over `ℝ`. -/
@[expose] noncomputable def chebyshevMap (n : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x

theorem chebyshevMap_def (n : ℕ) (x : ℝ) :
    chebyshevMap n x = (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x :=
  rfl

/-- Trigonometric characterization `T_n(cos θ) = cos (n * θ)`. -/
theorem chebyshevMap_cos (n : ℕ) (θ : ℝ) :
    chebyshevMap n (Real.cos θ) = Real.cos ((n : ℝ) * θ) := by
  simp [chebyshevMap_def]

/-- Trigonometric formula `T_n(x) = cos (n * arccos x)` for `x ∈ [-1, 1]`. -/
theorem chebyshevMap_eq_cos_arccos (n : ℕ) {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    chebyshevMap n x = Real.cos ((n : ℝ) * Real.arccos x) := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx1 hx2
  calc
    chebyshevMap n x = chebyshevMap n (Real.cos (Real.arccos x)) := by rw [hcos]
    _ = Real.cos ((n : ℝ) * Real.arccos x) := chebyshevMap_cos n (Real.arccos x)

/-- On `[-1, 1]`, `T_n(x)` takes values in `[-1, 1]`. -/
theorem abs_chebyshevMap_le_one (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |chebyshevMap n x| ≤ 1 := by
  rw [abs_le] at hx
  rw [chebyshevMap_eq_cos_arccos n hx.1 hx.2]
  exact Real.abs_cos_le_one _

/-- Explicit polynomial formula `T_2(x) = 2 * x ^ 2 - 1` (Appendix C). -/
theorem chebyshevMap_two (x : ℝ) : chebyshevMap 2 x = 2 * x ^ 2 - 1 := by
  have hT : Polynomial.Chebyshev.T ℝ (2 : ℤ) = 2 * Polynomial.X ^ 2 - 1 :=
    Polynomial.Chebyshev.T_two ℝ
  simp [chebyshevMap_def, hT]

/-- Explicit polynomial formula `T_3(x) = 4 * x ^ 3 - 3 * x` (Appendix C). -/
theorem chebyshevMap_three (x : ℝ) : chebyshevMap 3 x = 4 * x ^ 3 - 3 * x := by
  have hT : Polynomial.Chebyshev.T ℝ (3 : ℤ) = 4 * Polynomial.X ^ 3 - 3 * Polynomial.X := by
    have h := Polynomial.Chebyshev.T_add_two ℝ (1 : ℤ)
    norm_num at h
    rw [h, Polynomial.Chebyshev.T_two]
    ring
  simp [chebyshevMap_def, hT]

/-- Explicit polynomial formula `T_4(x) = 8 * x ^ 4 - 8 * x ^ 2 + 1` (Appendix C). -/
theorem chebyshevMap_four (x : ℝ) : chebyshevMap 4 x = 8 * x ^ 4 - 8 * x ^ 2 + 1 := by
  have hT3 : Polynomial.Chebyshev.T ℝ (3 : ℤ) = 4 * Polynomial.X ^ 3 - 3 * Polynomial.X := by
    have h := Polynomial.Chebyshev.T_add_two ℝ (1 : ℤ)
    norm_num at h
    rw [h, Polynomial.Chebyshev.T_two]
    ring
  have hT4 : Polynomial.Chebyshev.T ℝ (4 : ℤ) =
      8 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 2 + 1 := by
    have h := Polynomial.Chebyshev.T_add_two ℝ (2 : ℤ)
    norm_num at h
    rw [hT3, Polynomial.Chebyshev.T_two] at h
    rw [h]
    ring
  simp [chebyshevMap_def, hT4]

/-- One step of `N` nonlocally coupled `n`-th order Chebyshev maps with coupling strength `K`
and coupling range `Pc` (Appendix C, `nonlocal_ckr_PRE_final.tex:320-337`). Since Appendix C
cites Eq. (1) and coupled logistic maps without printing the explicit Chebyshev update formula,
this adopts the standard diffusive-output coupled-map-lattice form
`T_n(x_j) + (K / (2 * Pc)) * ∑_{m=1}^{Pc} (T_n(x_{j+m}) + T_n(x_{j-m}) - 2 * T_n(x_j))`. -/
@[expose] noncomputable def coupledChebyshevStep {N : ℕ} [NeZero N] (n : ℕ) (K : ℝ) (Pc : ℕ)
    (x : Fin N → ℝ) (j : Fin N) : ℝ :=
  chebyshevMap n (x j) +
    (K / (2 * (Pc : ℝ))) *
      ∑ m ∈ Finset.Icc 1 Pc,
        ((chebyshevMap n (x (j + Fin.ofNat N m)) - chebyshevMap n (x j)) +
         (chebyshevMap n (x (j - Fin.ofNat N m)) - chebyshevMap n (x j)))

theorem coupledChebyshevStep_def {N : ℕ} [NeZero N] (n : ℕ) (K : ℝ) (Pc : ℕ)
    (x : Fin N → ℝ) (j : Fin N) :
    coupledChebyshevStep n K Pc x j =
      chebyshevMap n (x j) +
        (K / (2 * (Pc : ℝ))) *
          ∑ m ∈ Finset.Icc 1 Pc,
            ((chebyshevMap n (x (j + Fin.ofNat N m)) - chebyshevMap n (x j)) +
             (chebyshevMap n (x (j - Fin.ofNat N m)) - chebyshevMap n (x j))) :=
  rfl

/-- Fully synchronized states `x_j = c` evolve according to the uncoupled Chebyshev map `T_n`
(Appendix C). -/
theorem coupledChebyshevStep_const {N : ℕ} [NeZero N] (n : ℕ) (K : ℝ) (Pc : ℕ) (c : ℝ) :
    coupledChebyshevStep (N := N) n K Pc (fun _ ↦ c) = fun _ ↦ chebyshevMap n c := by
  ext j
  simp only [coupledChebyshevStep_def, sub_self, add_zero, Finset.sum_const_zero, mul_zero]

/-- For `K ∈ [0, 1]` and `Pc ≥ 1`, the cube `[-1, 1]^N` is forward-invariant under the
nonlocally coupled Chebyshev system. -/
theorem coupledChebyshevStep_mem_Icc {N : ℕ} [NeZero N] (n : ℕ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK1 : K ≤ 1) {Pc : ℕ} (hPc : 1 ≤ Pc) {x : Fin N → ℝ} (hx : ∀ j, |x j| ≤ 1)
    (j : Fin N) :
    |coupledChebyshevStep n K Pc x j| ≤ 1 := by
  have hPc_pos : (0 : ℝ) < (Pc : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_eq :
      ∑ m ∈ Finset.Icc 1 Pc,
        ((chebyshevMap n (x (j + Fin.ofNat N m)) - chebyshevMap n (x j)) +
         (chebyshevMap n (x (j - Fin.ofNat N m)) - chebyshevMap n (x j))) =
      (∑ m ∈ Finset.Icc 1 Pc,
        (chebyshevMap n (x (j + Fin.ofNat N m)) + chebyshevMap n (x (j - Fin.ofNat N m)))) -
      2 * (Pc : ℝ) * chebyshevMap n (x j) := by
    have hcard : (Finset.Icc 1 Pc).card = Pc := by simp
    simp only [sub_add_sub_comm, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    ring
  have hrew :
      coupledChebyshevStep n K Pc x j =
        (1 - K) * chebyshevMap n (x j) +
          (K / (2 * (Pc : ℝ))) *
            ∑ m ∈ Finset.Icc 1 Pc,
              (chebyshevMap n (x (j + Fin.ofNat N m)) +
                chebyshevMap n (x (j - Fin.ofNat N m))) := by
    rw [coupledChebyshevStep_def, hsum_eq]
    field_simp [hPc_pos.ne']
    ring
  have hS_bound :
      |∑ m ∈ Finset.Icc 1 Pc,
          (chebyshevMap n (x (j + Fin.ofNat N m)) +
            chebyshevMap n (x (j - Fin.ofNat N m)))| ≤
        2 * (Pc : ℝ) := by
    calc
      |∑ m ∈ Finset.Icc 1 Pc,
          (chebyshevMap n (x (j + Fin.ofNat N m)) +
            chebyshevMap n (x (j - Fin.ofNat N m)))| ≤
          ∑ m ∈ Finset.Icc 1 Pc,
            |chebyshevMap n (x (j + Fin.ofNat N m)) +
              chebyshevMap n (x (j - Fin.ofNat N m))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 Pc, (2 : ℝ) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        calc
          |chebyshevMap n (x (j + Fin.ofNat N m)) +
              chebyshevMap n (x (j - Fin.ofNat N m))| ≤
              |chebyshevMap n (x (j + Fin.ofNat N m))| +
                |chebyshevMap n (x (j - Fin.ofNat N m))| :=
            abs_add_le _ _
          _ ≤ 1 + 1 := add_le_add (abs_chebyshevMap_le_one n (hx _))
              (abs_chebyshevMap_le_one n (hx _))
          _ = 2 := by norm_num
      _ = 2 * (Pc : ℝ) := by
        simp [mul_comm]
  rw [hrew]
  calc
    |(1 - K) * chebyshevMap n (x j) +
        (K / (2 * (Pc : ℝ))) *
          ∑ m ∈ Finset.Icc 1 Pc,
            (chebyshevMap n (x (j + Fin.ofNat N m)) +
              chebyshevMap n (x (j - Fin.ofNat N m)))| ≤
        |(1 - K) * chebyshevMap n (x j)| +
          |(K / (2 * (Pc : ℝ))) *
            ∑ m ∈ Finset.Icc 1 Pc,
              (chebyshevMap n (x (j + Fin.ofNat N m)) +
                chebyshevMap n (x (j - Fin.ofNat N m)))| :=
      abs_add_le _ _
    _ = (1 - K) * |chebyshevMap n (x j)| +
          (K / (2 * (Pc : ℝ))) *
            |∑ m ∈ Finset.Icc 1 Pc,
              (chebyshevMap n (x (j + Fin.ofNat N m)) +
                chebyshevMap n (x (j - Fin.ofNat N m)))| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hK1),
        abs_of_nonneg (div_nonneg hK0 (by positivity))]
    _ ≤ (1 - K) * 1 + (K / (2 * (Pc : ℝ))) * (2 * (Pc : ℝ)) := by
      refine add_le_add
        (mul_le_mul_of_nonneg_left (abs_chebyshevMap_le_one n (hx j)) (sub_nonneg.mpr hK1))
        (mul_le_mul_of_nonneg_left hS_bound (div_nonneg hK0 (by positivity)))
    _ = 1 := by
      field_simp [hPc_pos.ne']
      ring

end ChebyshevMaps

end Papers.arxiv_2506_10828

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Erokhovets, Elena Erokhovets, "On
   uniqueness of the equivariant smooth structure on a real moment-angle manifold",
   arXiv:2503.00446, https://arxiv.org/abs/2503.00446. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Basic.Real.Sign

import PaperLib.Topology.Circle.Bruschlinsky
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Equivariant Polar Decomposition and Phase Continuity (`arXiv:2503.00446`, Lemma 4.5(1))

Formalizes the polar-coordinate structure and Lemma 4.5 (`\label{RPl2}`) Part (1) setup:
- `TorusEquivC1Diffeo`: `(Fin n → Circle)`-equivariant `C^1` diffeomorphism `f : A → B` between
  open `(Fin n → Circle)`-invariant neighborhoods `A, B ⊆ Fin n → ℂ` of `0`;
- `radiusMap`, `signedRadiusMap`, `phaseUnit`, `partialG`, `partialSigned`;
- Jacobian rotation and vanishing identities (`dfDu_eq_zero_of_coord_zero_ne`,
  `dfDu_eq_zero_of_other_coord_zero`, `dfDv_eq_I_mul_dfDu_of_zero`, `dfDu_ne_zero_of_zero`,
  `apply_div_coord_eq_neg_I_mul_dfDv`);
- Continuity of the `Circle`-valued phase map `phaseUnit D.f · j` on `nonnegSlice D.A`, plus
  existence of continuous real-valued lifts `ψ_j : nonnegSlice D.A → ℝ` whenever `nonnegSlice D.A`
  is star-convex at `0`.

## Formalization notes

In `main.tex` Lemma 4.5(1) (`\label{RPl2}`, lines 608–612), existence of global continuous
real-valued phase functions $\psi_k \colon A \cap \mathbb{R}^n_{\ge} \to \mathbb{R}$ requires
contractibility/simple connectedness (e.g. star-convexity at $0$, which holds on every vertex
slice $S_v^P \cap \mathbb{R}^n_{\ge}$ used in Theorem 4.1) whereas the `Circle`-valued phase
`phaseUnit` is unconditionally continuous on arbitrary open $(S^1)^n$-invariant $A \ni 0$; see
`README.md#formalization-notes` and `Papers/arxiv_2503_00446/PhaseLiftCounterexample.lean`.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_00446

open Filter Function Set Topology

variable {n : ℕ}

/-- Coordinatewise torus action of `Fin n → Circle` on `Fin n → ℂ`. -/
def torusSmul (t : Fin n → Circle) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun k ↦ (t k : ℂ) * z k

/-- Coordinatewise sign action of `Fin n → ℤˣ` on `Fin n → ℝ`. -/
def signSmul (ε : Fin n → ℤˣ) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun k ↦ ((ε k : ℤ) : ℝ) * u k

/-- Canonical real inclusion `ℝ^n ↪ ℂ^n`. -/
def complexOfReal (u : Fin n → ℝ) : Fin n → ℂ :=
  fun k ↦ (u k : ℂ)

/-- Real slice `A ∩ ℝ^n` of a subset `A ⊆ ℂ^n`. -/
def realSlice (A : Set (Fin n → ℂ)) : Set (Fin n → ℝ) :=
  {u | complexOfReal u ∈ A}

/-- Nonnegative quadrant slice `A ∩ ℝ^n_≥` of a subset `A ⊆ ℂ^n`. -/
def nonnegSlice (A : Set (Fin n → ℂ)) : Set (Fin n → ℝ) :=
  {R | (∀ k, 0 ≤ R k) ∧ complexOfReal R ∈ A}

/-- Induced radius map `g_k(R) = ‖f_k(R)‖` on `Fin n → ℝ`. -/
def radiusMap (f : (Fin n → ℂ) → (Fin n → ℂ)) (R : Fin n → ℝ) : Fin n → ℝ :=
  fun k ↦ ‖f (complexOfReal R) k‖

/-- Signed real extension `f̂_k(u) = sign(u_k) g_k(|u_1|, ..., |u_n|)`. -/
def signedRadiusMap (f : (Fin n → ℂ) → (Fin n → ℂ)) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun k ↦ Real.sign (u k) * radiusMap f (fun j ↦ |u j|) k

/-- Standard real-axis unit vector `e_k` in `Fin n → ℂ`. -/
def eRe (k : Fin n) : Fin n → ℂ := Pi.single k (1 : ℂ)

/-- Standard imaginary-axis unit vector `i e_k` in `Fin n → ℂ`. -/
def eIm (k : Fin n) : Fin n → ℂ := Pi.single k Complex.I

/-- Real partial derivative `∂f_j/∂u_k (z)`. -/
def dfDu (f : (Fin n → ℂ) → (Fin n → ℂ)) (j k : Fin n) (z : Fin n → ℂ) : ℂ :=
  fderiv ℝ (fun w ↦ f w j) z (eRe k)

theorem dfDu_def (f : (Fin n → ℂ) → (Fin n → ℂ)) (j k : Fin n) (z : Fin n → ℂ) :
    dfDu f j k z = fderiv ℝ (fun w ↦ f w j) z (eRe k) := by rfl

/-- Imaginary partial derivative `∂f_j/∂v_k (z)`. -/
def dfDv (f : (Fin n → ℂ) → (Fin n → ℂ)) (j k : Fin n) (z : Fin n → ℂ) : ℂ :=
  fderiv ℝ (fun w ↦ f w j) z (eIm k)

/-- Normalize a nonzero complex number to the unit circle `Circle`, defaulting to `1` at `0`. -/
def normalizeCircle (w : ℂ) : Circle :=
  if hw : w = 0 then 1
  else ⟨w / (‖w‖ : ℂ), by
    have hnorm : ‖w / (‖w‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w),
        div_self (norm_ne_zero_iff.mpr hw)]
    simpa [Submonoid.unitSphere] using hnorm⟩

/-- Unconditional `Circle`-valued phase map `ω_k(R) = e^{i ψ_k(R)}` defined for all `R` by
normalizing `f_k(R)` when `R k ≠ 0` and normalizing `∂f_k/∂u_k (R)` when `R k = 0`. -/
def phaseUnit (f : (Fin n → ℂ) → (Fin n → ℂ)) (R : Fin n → ℝ) (k : Fin n) : Circle :=
  if R k = 0 then normalizeCircle (dfDu f k k (complexOfReal R))
  else normalizeCircle (f (complexOfReal R) k)

/-- Unified formula for the partial / right-hand partial derivatives `∂g_k/∂R_l` on
`nonnegSlice A`. -/
def partialG (f : (Fin n → ℂ) → (Fin n → ℂ)) (k l : Fin n) (R : Fin n → ℝ) : ℝ :=
  (starRingEnd ℂ (phaseUnit f R k : ℂ) * dfDu f k l (complexOfReal R)).re

/-- Partial derivatives of the signed extension `signedRadiusMap f` on `realSlice A`. -/
def partialSigned (f : (Fin n → ℂ) → (Fin n → ℂ)) (k l : Fin n) (u : Fin n → ℝ) : ℝ :=
  if k = l then partialG f k k (fun j ↦ |u j|)
  else Real.sign (u k) * Real.sign (u l) * partialG f k l (fun j ↦ |u j|)

/-- Bundled hypotheses of a `(Fin n → Circle)`-equivariant `C^1` diffeomorphism `f : A → B`
(with `C^1` inverse `fInv : B → A`) between open `(Fin n → Circle)`-invariant neighborhoods
`A, B ⊆ Fin n → ℂ` of `0`. -/
structure TorusEquivC1Diffeo (n : ℕ) where
  /-- Source open `(Fin n → Circle)`-invariant neighborhood of `0` in `Fin n → ℂ`. -/
  A : Set (Fin n → ℂ)
  /-- Target open `(Fin n → Circle)`-invariant neighborhood of `0` in `Fin n → ℂ`. -/
  B : Set (Fin n → ℂ)
  /-- Forward `(Fin n → Circle)`-equivariant `C^1` map `A → B`. -/
  f : (Fin n → ℂ) → (Fin n → ℂ)
  /-- Inverse `C^1` map `B → A`. -/
  fInv : (Fin n → ℂ) → (Fin n → ℂ)
  isOpen_A : IsOpen A
  isOpen_B : IsOpen B
  zero_mem_A : (0 : Fin n → ℂ) ∈ A
  zero_mem_B : (0 : Fin n → ℂ) ∈ B
  A_inv : ∀ (t : Fin n → Circle) {z}, z ∈ A → torusSmul t z ∈ A
  B_inv : ∀ (t : Fin n → Circle) {z}, z ∈ B → torusSmul t z ∈ B
  mapsTo : Set.MapsTo f A B
  inv_mapsTo : Set.MapsTo fInv B A
  leftInvOn : Set.LeftInvOn fInv f A
  rightInvOn : Set.RightInvOn fInv f B
  contDiffOn_f : ContDiffOn ℝ 1 f A
  contDiffOn_fInv : ContDiffOn ℝ 1 fInv B
  equivariant : ∀ (t : Fin n → Circle) {z}, z ∈ A → f (torusSmul t z) = torusSmul t (f z)

@[simp] theorem torusSmul_apply (t : Fin n → Circle) (z : Fin n → ℂ) (k : Fin n) :
    torusSmul t z k = (t k : ℂ) * z k := by rfl

@[simp] theorem signSmul_apply (ε : Fin n → ℤˣ) (u : Fin n → ℝ) (k : Fin n) :
    signSmul ε u k = ((ε k : ℤ) : ℝ) * u k := by rfl

@[simp] theorem complexOfReal_apply (u : Fin n → ℝ) (k : Fin n) :
    complexOfReal u k = (u k : ℂ) := by rfl

@[simp] theorem radiusMap_apply (f : (Fin n → ℂ) → (Fin n → ℂ)) (R : Fin n → ℝ) (k : Fin n) :
    radiusMap f R k = ‖f (complexOfReal R) k‖ := by rfl

@[simp] theorem signedRadiusMap_apply (f : (Fin n → ℂ) → (Fin n → ℂ)) (u : Fin n → ℝ) (k : Fin n) :
    signedRadiusMap f u k = Real.sign (u k) * radiusMap f (fun j ↦ |u j|) k := by rfl

theorem continuous_complexOfReal : Continuous (complexOfReal (n := n)) :=
  continuous_pi fun k ↦ Complex.continuous_ofReal.comp (continuous_apply k)

theorem isOpen_realSlice {A : Set (Fin n → ℂ)} (hA : IsOpen A) : IsOpen (realSlice A) :=
  hA.preimage continuous_complexOfReal

theorem nonnegSlice_subset_realSlice (A : Set (Fin n → ℂ)) : nonnegSlice A ⊆ realSlice A :=
  fun _ h ↦ h.2

@[simp] theorem mem_realSlice_iff (A : Set (Fin n → ℂ)) (u : Fin n → ℝ) :
    u ∈ realSlice A ↔ complexOfReal u ∈ A := by rfl

@[simp] theorem mem_nonnegSlice_iff (A : Set (Fin n → ℂ)) (R : Fin n → ℝ) :
    R ∈ nonnegSlice A ↔ (∀ k, 0 ≤ R k) ∧ complexOfReal R ∈ A := by rfl

theorem phaseUnit_def (f : (Fin n → ℂ) → (Fin n → ℂ)) (R : Fin n → ℝ) (k : Fin n) :
    phaseUnit f R k =
      if R k = 0 then normalizeCircle (dfDu f k k (complexOfReal R))
      else normalizeCircle (f (complexOfReal R) k) := by rfl

theorem partialG_def (f : (Fin n → ℂ) → (Fin n → ℂ)) (k l : Fin n) (R : Fin n → ℝ) :
    partialG f k l R =
      (starRingEnd ℂ (phaseUnit f R k : ℂ) * dfDu f k l (complexOfReal R)).re := by rfl

theorem partialSigned_def (f : (Fin n → ℂ) → (Fin n → ℂ)) (k l : Fin n) (u : Fin n → ℝ) :
    partialSigned f k l u =
      if k = l then partialG f k k (fun j ↦ |u j|)
      else Real.sign (u k) * Real.sign (u l) * partialG f k l (fun j ↦ |u j|) := by rfl

@[simp] theorem partialSigned_diag (f : (Fin n → ℂ) → (Fin n → ℂ)) (k : Fin n) (u : Fin n → ℝ) :
    partialSigned f k k u = partialG f k k (fun j ↦ |u j|) := by
  simp [partialSigned]

theorem partialSigned_of_ne (f : (Fin n → ℂ) → (Fin n → ℂ)) {k l : Fin n} (hkl : k ≠ l)
    (u : Fin n → ℝ) :
    partialSigned f k l u =
      Real.sign (u k) * Real.sign (u l) * partialG f k l (fun j ↦ |u j|) := by
  simp [partialSigned, hkl]

theorem coe_normalizeCircle {w : ℂ} (hw : w ≠ 0) :
    (normalizeCircle w : ℂ) = w / (‖w‖ : ℂ) := by
  simp [normalizeCircle, hw]

theorem continuousAt_normalizeCircle {w : ℂ} (hw : w ≠ 0) :
    ContinuousAt normalizeCircle w := by
  have hsub : IsInducing (Subtype.val : Circle → ℂ) := IsInducing.subtypeVal
  have heq : (fun z : ℂ ↦ (normalizeCircle z : ℂ)) =ᶠ[𝓝 w] fun z ↦ z / (‖z‖ : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds hw] with z hz
    exact coe_normalizeCircle hz
  have hnorm_ne : ((‖w‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  have hdiv : ContinuousAt (fun z : ℂ ↦ z / (‖z‖ : ℂ)) w :=
    continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
      hnorm_ne
  exact hsub.tendsto_nhds_iff.mpr (hdiv.congr heq.symm).tendsto

theorem coe_normalizeCircle_mul_norm {w : ℂ} (hw : w ≠ 0) :
    (normalizeCircle w : ℂ) * (‖w‖ : ℂ) = w := by
  rw [coe_normalizeCircle hw,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))]

theorem normalizeCircle_smul_pos {w : ℂ} {r : ℝ} (hr : 0 < r) :
    normalizeCircle ((r : ℂ) * w) = normalizeCircle w := by
  by_cases hw : w = 0
  · simp [hw, normalizeCircle]
  · have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hrw : (r : ℂ) * w ≠ 0 := mul_ne_zero hr0 hw
    apply Circle.ext
    rw [coe_normalizeCircle hrw, coe_normalizeCircle hw, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, Complex.ofReal_mul, mul_div_mul_left _ _ hr0]

private theorem torusSmul_one (z : Fin n → ℂ) : torusSmul 1 z = z := by
  ext k; simp [torusSmul]

private theorem torusSmul_mul (t₁ t₂ : Fin n → Circle) (z : Fin n → ℂ) :
    torusSmul (t₁ * t₂) z = torusSmul t₁ (torusSmul t₂ z) := by
  ext k; simp [torusSmul, mul_assoc]

private theorem torusSmul_inv_smul (t : Fin n → Circle) (z : Fin n → ℂ) :
    torusSmul t⁻¹ (torusSmul t z) = z := by
  rw [← torusSmul_mul, inv_mul_cancel, torusSmul_one]

private theorem eq_torusSmul_norm (z : Fin n → ℂ) :
    z = torusSmul (fun k ↦ normalizeCircle (z k)) (complexOfReal fun k ↦ ‖z k‖) := by
  ext k
  by_cases hzk : z k = 0
  · simp [torusSmul, complexOfReal, hzk]
  · simp only [torusSmul_apply, complexOfReal_apply]
    exact (coe_normalizeCircle_mul_norm hzk).symm

private theorem torusSmul_complexOfReal_sign (ε : Fin n → ℤˣ) (u : Fin n → ℝ) :
    torusSmul (fun k ↦ if ε k = 1 then (1 : Circle) else -1) (complexOfReal u) =
      complexOfReal (signSmul ε u) := by
  ext k
  rcases Int.units_eq_one_or (ε k) with h | h <;> simp [h, torusSmul, complexOfReal, signSmul]

theorem complexOfReal_add_smul_eRe (u : Fin n → ℝ) (k : Fin n) (t : ℝ) :
    complexOfReal (u + t • Pi.single k (1 : ℝ)) = complexOfReal u + t • eRe k := by
  ext j
  by_cases hjk : j = k
  · subst hjk; simp [complexOfReal, eRe]
  · simp [complexOfReal, eRe, Pi.single_eq_of_ne hjk]

theorem update_eq_add_smul {u : Fin n → ℝ} {k : Fin n} (huk : u k = 0) (t : ℝ) :
    Function.update u k t = u + t • Pi.single k (1 : ℝ) := by
  ext j
  by_cases hjk : j = k
  · subst hjk; simp [huk]
  · simp [Function.update_of_ne hjk, Pi.single_eq_of_ne hjk]

theorem update_eq_add_sub_smul (u : Fin n → ℝ) (k : Fin n) (t : ℝ) :
    Function.update u k t = u + (t - u k) • Pi.single k (1 : ℝ) := by
  ext j
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [Function.update_of_ne hjk, Pi.single_eq_of_ne hjk]

theorem abs_update_eq (u : Fin n → ℝ) (k : Fin n) (t : ℝ) :
    (fun j ↦ |Function.update u k t j|) = Function.update (fun j ↦ |u j|) k |t| := by
  ext j
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [Function.update_of_ne hjk]

theorem Ici_zero_diff_singleton : Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) := by
  ext x; simp [lt_iff_le_and_ne, ne_comm]

private theorem hasDerivAt_cexp_mul_I_zero :
    HasDerivAt (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) Complex.I 0 := by
  have h0 : HasDerivAt (fun z : ℂ ↦ Complex.exp (z * Complex.I))
      (Complex.exp (0 * Complex.I) * Complex.I) (0 : ℂ) := by
    simpa using (HasDerivAt.mul_const (hasDerivAt_id (0 : ℂ)) Complex.I).cexp
  simpa using h0.comp_ofReal

theorem tendsto_abs_nhdsWithin_ne_zero :
    Tendsto (fun s : ℝ ↦ |s|) (𝓝[≠] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun s : ℝ ↦ |s|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
      continuous_abs.continuousAt.tendsto
    rw [abs_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact abs_pos.mpr hs

namespace TorusEquivC1Diffeo

variable (D : TorusEquivC1Diffeo n)

/-- The inverse `D.fInv` is also `(Fin n → Circle)`-equivariant on `D.B`. -/
theorem equivariant_inv (t : Fin n → Circle) {w : Fin n → ℂ} (hw : w ∈ D.B) :
    D.fInv (torusSmul t w) = torusSmul t (D.fInv w) := by
  have h1 : D.fInv w ∈ D.A := D.inv_mapsTo hw
  have h2 : torusSmul t (D.fInv w) ∈ D.A := D.A_inv t h1
  have h3 : D.f (torusSmul t (D.fInv w)) = torusSmul t w := by
    rw [D.equivariant t h1, D.rightInvOn hw]
  calc D.fInv (torusSmul t w) = D.fInv (D.f (torusSmul t (D.fInv w))) := by rw [h3]
    _ = torusSmul t (D.fInv w) := D.leftInvOn h2

/-- Symmetry of the `TorusEquivC1Diffeo` data under swapping `f` and `fInv`. -/
def symm : TorusEquivC1Diffeo n where
  A := D.B
  B := D.A
  f := D.fInv
  fInv := D.f
  isOpen_A := D.isOpen_B
  isOpen_B := D.isOpen_A
  zero_mem_A := D.zero_mem_B
  zero_mem_B := D.zero_mem_A
  A_inv := D.B_inv
  B_inv := D.A_inv
  mapsTo := D.inv_mapsTo
  inv_mapsTo := D.mapsTo
  leftInvOn := D.rightInvOn
  rightInvOn := D.leftInvOn
  contDiffOn_f := D.contDiffOn_fInv
  contDiffOn_fInv := D.contDiffOn_f
  equivariant := fun t _ hw ↦ D.equivariant_inv t hw

@[simp] theorem symm_A : D.symm.A = D.B := by rfl
@[simp] theorem symm_B : D.symm.B = D.A := by rfl
@[simp] theorem symm_f : D.symm.f = D.fInv := by rfl
@[simp] theorem symm_fInv : D.symm.fInv = D.f := by rfl

/-- Coordinate vanishing from equivariance: if `z k = 0`, then `D.f z k = 0`. -/
theorem apply_eq_zero_of_eq_zero {z : Fin n → ℂ} (hz : z ∈ D.A) {k : Fin n} (hzk : z k = 0) :
    D.f z k = 0 := by
  let t : Fin n → Circle := Function.update 1 k (-1 : Circle)
  have htz : torusSmul t z = z := by
    ext j
    by_cases hjk : j = k
    · subst hjk; simp [torusSmul, hzk]
    · simp [torusSmul, t, Function.update_of_ne hjk]
  have hfeq := congrFun (D.equivariant t hz) k
  rw [htz] at hfeq
  simp only [torusSmul_apply, t, Function.update_self, Circle.coe_neg, Circle.coe_one,
    neg_mul, one_mul] at hfeq
  exact CharZero.eq_neg_self_iff.mp hfeq

/-- Exact coordinate vanishing equivalence on `D.A`: `D.f z k = 0 ↔ z k = 0`. -/
theorem apply_eq_zero_iff {z : Fin n → ℂ} (hz : z ∈ D.A) (k : Fin n) :
    D.f z k = 0 ↔ z k = 0 := by
  refine ⟨fun hfk ↦ ?_, D.apply_eq_zero_of_eq_zero hz⟩
  have h := D.symm.apply_eq_zero_of_eq_zero (D.mapsTo hz) hfk
  simpa [symm, D.leftInvOn hz] using h

/-- Taking coordinate norms of `z ∈ D.A` stays in `nonnegSlice D.A`. -/
theorem norm_mem_nonnegSlice {z : Fin n → ℂ} (hz : z ∈ D.A) :
    (fun k ↦ ‖z k‖) ∈ nonnegSlice D.A := by
  refine ⟨fun k ↦ norm_nonneg _, ?_⟩
  let t : Fin n → Circle := fun k ↦ normalizeCircle (z k)
  have h : complexOfReal (fun k ↦ ‖z k‖) = torusSmul t⁻¹ z := by
    have heq := eq_torusSmul_norm z
    conv_rhs => rw [heq]
    exact (torusSmul_inv_smul t (complexOfReal fun k ↦ ‖z k‖)).symm
  rw [h]
  exact D.A_inv t⁻¹ hz

/-- Taking coordinate absolute values of `u ∈ realSlice D.A` stays in `nonnegSlice D.A`. -/
theorem abs_mem_nonnegSlice {u : Fin n → ℝ} (hu : u ∈ realSlice D.A) :
    (fun k ↦ |u k|) ∈ nonnegSlice D.A := by
  have h := D.norm_mem_nonnegSlice hu
  simpa only [complexOfReal_apply, Complex.norm_real, Real.norm_eq_abs] using h

/-- Invariance of `realSlice D.A` under coordinate sign changes `signSmul`. -/
theorem realSlice_sign_inv (ε : Fin n → ℤˣ) {u : Fin n → ℝ} (hu : u ∈ realSlice D.A) :
    signSmul ε u ∈ realSlice D.A := by
  change complexOfReal (signSmul ε u) ∈ D.A
  rw [← torusSmul_complexOfReal_sign]
  exact D.A_inv _ hu

/-- Norm invariance of `D.f` on `D.A`: `‖D.f z k‖ = radiusMap D.f (fun j ↦ ‖z j‖) k`. -/
theorem norm_apply_eq_radiusMap {z : Fin n → ℂ} (hz : z ∈ D.A) (k : Fin n) :
    ‖D.f z k‖ = radiusMap D.f (fun j ↦ ‖z j‖) k := by
  let R : Fin n → ℝ := fun j ↦ ‖z j‖
  have hR : complexOfReal R ∈ D.A := (D.norm_mem_nonnegSlice hz).2
  have hfz : D.f z = torusSmul (fun j ↦ normalizeCircle (z j)) (D.f (complexOfReal R)) := by
    conv_lhs => rw [eq_torusSmul_norm z]
    exact D.equivariant _ hR
  rw [hfz, torusSmul_apply, norm_mul, Circle.norm_coe, one_mul, radiusMap_apply]

/-- For `u ∈ realSlice D.A`, `‖D.f (complexOfReal u) k‖ = radiusMap D.f (fun j ↦ |u j|) k`. -/
theorem norm_apply_complexOfReal {u : Fin n → ℝ} (hu : u ∈ realSlice D.A) (k : Fin n) :
    ‖D.f (complexOfReal u) k‖ = radiusMap D.f (fun j ↦ |u j|) k := by
  simpa [complexOfReal_apply, Complex.norm_real, Real.norm_eq_abs] using
    D.norm_apply_eq_radiusMap hu k

theorem radiusMap_mapsTo : Set.MapsTo (radiusMap D.f) (nonnegSlice D.A) (nonnegSlice D.B) :=
  fun _ hR ↦ D.symm.norm_mem_nonnegSlice (D.mapsTo hR.2)

theorem radiusMap_leftInvOn :
    Set.LeftInvOn (radiusMap D.fInv) (radiusMap D.f) (nonnegSlice D.A) := by
  intro R hR
  ext k
  have h : ‖D.fInv (D.f (complexOfReal R)) k‖ = radiusMap D.fInv (radiusMap D.f R) k :=
    D.symm.norm_apply_eq_radiusMap (D.mapsTo hR.2) k
  rw [← h, D.leftInvOn hR.2]
  simp [Real.norm_eq_abs, abs_of_nonneg (hR.1 k)]

theorem radiusMap_rightInvOn :
    Set.RightInvOn (radiusMap D.fInv) (radiusMap D.f) (nonnegSlice D.B) :=
  D.symm.radiusMap_leftInvOn

theorem radiusMap_nonneg (R : Fin n → ℝ) (k : Fin n) : 0 ≤ radiusMap D.f R k :=
  norm_nonneg _

theorem radiusMap_eq_zero_iff {R : Fin n → ℝ} (hR : R ∈ nonnegSlice D.A) (k : Fin n) :
    radiusMap D.f R k = 0 ↔ R k = 0 := by
  rw [radiusMap_apply, norm_eq_zero, D.apply_eq_zero_iff hR.2 k, complexOfReal_apply,
    Complex.ofReal_eq_zero]

theorem continuousOn_radiusMap : ContinuousOn (radiusMap D.f) (nonnegSlice D.A) := by
  refine continuousOn_pi.mpr fun k ↦ ?_
  have hf : ContinuousOn D.f D.A := D.contDiffOn_f.continuousOn
  have hcomp : ContinuousOn (fun R : Fin n → ℝ ↦ D.f (complexOfReal R) k) (nonnegSlice D.A) :=
    (continuous_apply k).continuousOn.comp
      (hf.comp continuous_complexOfReal.continuousOn fun _ h ↦ h.2) (Set.mapsTo_univ _ _)
  exact continuous_norm.continuousOn.comp hcomp (Set.mapsTo_univ _ _)

/-- `radiusMap D.f` restricts to a homeomorphism `nonnegSlice D.A ≃ₜ nonnegSlice D.B`. -/
def radiusHomeomorph : nonnegSlice D.A ≃ₜ nonnegSlice D.B where
  toFun R := ⟨radiusMap D.f R.1, D.radiusMap_mapsTo R.2⟩
  invFun S := ⟨radiusMap D.fInv S.1, D.symm.radiusMap_mapsTo S.2⟩
  left_inv R := Subtype.ext (D.radiusMap_leftInvOn R.2)
  right_inv S := Subtype.ext (D.radiusMap_rightInvOn S.2)
  continuous_toFun := D.continuousOn_radiusMap.domRestrict.codRestrict _
  continuous_invFun := D.symm.continuousOn_radiusMap.domRestrict.codRestrict _

/-- Polar representation on `D.A` in terms of `radiusMap D.f` and `phaseUnit D.f`. -/
theorem polar_representation_circle {R : Fin n → ℝ} (hR : R ∈ nonnegSlice D.A)
    (φ : Fin n → Circle) (k : Fin n) :
    D.f (torusSmul φ (complexOfReal R)) k =
      (φ k : ℂ) * ((radiusMap D.f R k : ℂ) * (phaseUnit D.f R k : ℂ)) := by
  rw [D.equivariant φ hR.2, torusSmul_apply]
  congr 1
  by_cases hRk : R k = 0
  · have hfk : D.f (complexOfReal R) k = 0 :=
      (D.apply_eq_zero_iff hR.2 k).mpr (by simp [hRk])
    simp [radiusMap_apply, hfk]
  · have hfk : D.f (complexOfReal R) k ≠ 0 := by
      intro h0
      exact hRk (Complex.ofReal_eq_zero.mp ((D.apply_eq_zero_iff hR.2 k).mp h0))
    simp only [phaseUnit, ite_eq_right_iff.mpr (fun h ↦ absurd h hRk), radiusMap_apply]
    rw [mul_comm, coe_normalizeCircle_mul_norm hfk]

/-- Polar representation in angle coordinates `z_k = R_k * exp (I * φ_k)` using `phaseUnit`. -/
theorem polar_representation_exp {R : Fin n → ℝ} (hR : R ∈ nonnegSlice D.A)
    (φ : Fin n → ℝ) (k : Fin n) :
    D.f (fun j ↦ (R j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I)) k =
      (radiusMap D.f R k : ℂ) *
        (Complex.exp ((φ k : ℂ) * Complex.I) * (phaseUnit D.f R k : ℂ)) := by
  have heq : (fun j ↦ (R j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I)) =
      torusSmul (fun j ↦ Circle.exp (φ j)) (complexOfReal R) := by
    ext j; simp [torusSmul, complexOfReal, Circle.coe_exp, mul_comm]
  rw [heq, D.polar_representation_circle hR (fun j ↦ Circle.exp (φ j)) k, Circle.coe_exp]
  ring

theorem differentiableAt_f {z : Fin n → ℂ} (hz : z ∈ D.A) : DifferentiableAt ℝ D.f z :=
  (D.contDiffOn_f.differentiableOn one_ne_zero z hz).differentiableAt (D.isOpen_A.mem_nhds hz)

theorem differentiableAt_f_coord {z : Fin n → ℂ} (hz : z ∈ D.A) (j : Fin n) :
    DifferentiableAt ℝ (fun w ↦ D.f w j) z :=
  (differentiableAt_pi.mp (D.differentiableAt_f hz)) j

theorem hasDerivAt_f_eRe {z : Fin n → ℂ} (hz : z ∈ D.A) (j k : Fin n) :
    HasDerivAt (fun t : ℝ ↦ D.f (z + t • eRe k) j) (dfDu D.f j k z) 0 := by
  have h1 : HasFDerivAt (fun w ↦ D.f w j) (fderiv ℝ (fun w ↦ D.f w j) z) (z + (0 : ℝ) • eRe k) := by
    simpa using (D.differentiableAt_f_coord hz j).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ z + t • eRe k) (eRe k) 0 := by
    simpa using (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) (eRe k)).const_add z
  exact h1.comp_hasDerivAt 0 h2

theorem hasDerivAt_f_eIm {z : Fin n → ℂ} (hz : z ∈ D.A) (j k : Fin n) :
    HasDerivAt (fun t : ℝ ↦ D.f (z + t • eIm k) j) (dfDv D.f j k z) 0 := by
  have h1 : HasFDerivAt (fun w ↦ D.f w j) (fderiv ℝ (fun w ↦ D.f w j) z) (z + (0 : ℝ) • eIm k) := by
    simpa using (D.differentiableAt_f_coord hz j).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ z + t • eIm k) (eIm k) 0 := by
    simpa using (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) (eIm k)).const_add z
  exact h1.comp_hasDerivAt 0 h2

theorem continuousOn_dfDu (j k : Fin n) : ContinuousOn (dfDu D.f j k) D.A := by
  have hf' : ContDiffOn ℝ 1 (fun w ↦ D.f w j) D.A := (contDiffOn_pi.mp D.contDiffOn_f) j
  have hfd : ContinuousOn (fderivWithin ℝ (fun w ↦ D.f w j) D.A) D.A :=
    (contDiffOn_succ_iff_fderivWithin (n := 0) D.isOpen_A.uniqueDiffOn).mp hf' |>.2.2.continuousOn
  have hfd' : ContinuousOn (fderiv ℝ (fun w ↦ D.f w j)) D.A :=
    hfd.congr fun z hz ↦ (fderivWithin_of_isOpen D.isOpen_A hz).symm
  exact (ContinuousLinearMap.apply ℝ ℂ (eRe k)).continuous.comp_continuousOn hfd'

theorem continuousOn_dfDv (j k : Fin n) : ContinuousOn (dfDv D.f j k) D.A := by
  have hf' : ContDiffOn ℝ 1 (fun w ↦ D.f w j) D.A := (contDiffOn_pi.mp D.contDiffOn_f) j
  have hfd : ContinuousOn (fderivWithin ℝ (fun w ↦ D.f w j) D.A) D.A :=
    (contDiffOn_succ_iff_fderivWithin (n := 0) D.isOpen_A.uniqueDiffOn).mp hf' |>.2.2.continuousOn
  have hfd' : ContinuousOn (fderiv ℝ (fun w ↦ D.f w j)) D.A :=
    hfd.congr fun z hz ↦ (fderivWithin_of_isOpen D.isOpen_A hz).symm
  exact (ContinuousLinearMap.apply ℝ ℂ (eIm k)).continuous.comp_continuousOn hfd'

/-- Off-diagonal real partial derivative vanishing: if `z j = 0` and `k ≠ j`, then
`∂f_j/∂u_k (z) = 0`. -/
theorem dfDu_eq_zero_of_coord_zero_ne {z : Fin n → ℂ} (hz : z ∈ D.A) {j k : Fin n}
    (hzj : z j = 0) (hkj : k ≠ j) : dfDu D.f j k z = 0 := by
  have h0 : (fun t : ℝ ↦ D.f (z + t • eRe k) j) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℂ) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ z + t • eRe k) 0 := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds (by simpa using D.isOpen_A.mem_nhds hz)] with t ht
    refine D.apply_eq_zero_of_eq_zero ht ?_
    simp [eRe, Pi.single_eq_of_ne hkj.symm, hzj]
  exact (D.hasDerivAt_f_eRe hz j k).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq h0)

/-- Off-diagonal imaginary partial derivative vanishing: if `z j = 0` and `k ≠ j`, then
`∂f_j/∂v_k (z) = 0`. -/
theorem dfDv_eq_zero_of_coord_zero_ne {z : Fin n → ℂ} (hz : z ∈ D.A) {j k : Fin n}
    (hzj : z j = 0) (hkj : k ≠ j) : dfDv D.f j k z = 0 := by
  have h0 : (fun t : ℝ ↦ D.f (z + t • eIm k) j) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℂ) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ z + t • eIm k) 0 := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds (by simpa using D.isOpen_A.mem_nhds hz)] with t ht
    refine D.apply_eq_zero_of_eq_zero ht ?_
    simp [eIm, Pi.single_eq_of_ne hkj.symm, hzj]
  exact (D.hasDerivAt_f_eIm hz j k).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq h0)

/-- Evenness in `u_l` when `z l = 0` and `l ≠ j`: `∂f_j/∂u_l (z) = 0`. -/
theorem dfDu_eq_zero_of_other_coord_zero {z : Fin n → ℂ} (hz : z ∈ D.A) {j l : Fin n}
    (hzl : z l = 0) (hjl : j ≠ l) : dfDu D.f j l z = 0 := by
  let t0 : Fin n → Circle := Function.update 1 l (-1 : Circle)
  have heven : (fun s : ℝ ↦ D.f (z + (-s) • eRe l) j) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ D.f (z + s • eRe l) j := by
    have hcont : ContinuousAt (fun s : ℝ ↦ z + s • eRe l) 0 := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds (by simpa using D.isOpen_A.mem_nhds hz)] with s hs
    have hsmul : z + (-s) • eRe l = torusSmul t0 (z + s • eRe l) := by
      ext m
      by_cases hml : m = l
      · subst hml; simp [torusSmul, t0, eRe, hzl]
      · simp [torusSmul, t0, Function.update_of_ne hml, eRe, Pi.single_eq_of_ne hml]
    rw [hsmul, D.equivariant t0 hs, torusSmul_apply]
    simp [t0, Function.update_of_ne hjl]
  have hd_neg : HasDerivAt (fun s : ℝ ↦ D.f (z + (-s) • eRe l) j) (-dfDu D.f j l z) 0 := by
    have h := HasDerivAt.scomp_of_eq 0 (D.hasDerivAt_f_eRe hz j l) (hasDerivAt_neg (0 : ℝ))
      neg_zero.symm
    simpa [Function.comp_def] using h
  have hd_pos : HasDerivAt (fun s : ℝ ↦ D.f (z + (-s) • eRe l) j) (dfDu D.f j l z) 0 :=
    (D.hasDerivAt_f_eRe hz j l).congr_of_eventuallyEq heven
  exact CharZero.eq_neg_self_iff.mp (hd_neg.unique hd_pos).symm

/-- Cauchy–Riemann rotation identity at `z j = 0`: `∂f_j/∂v_j (z) = i * ∂f_j/∂u_j (z)`. -/
theorem dfDv_eq_I_mul_dfDu_of_zero {z : Fin n → ℂ} (hz : z ∈ D.A) {j : Fin n} (hzj : z j = 0) :
    dfDv D.f j j z = Complex.I * dfDu D.f j j z := by
  let cI : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
  let tI : Fin n → Circle := Function.update 1 j cI
  have hrel : (fun s : ℝ ↦ D.f (z + s • eIm j) j) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ Complex.I * D.f (z + s • eRe j) j := by
    have hcont : ContinuousAt (fun s : ℝ ↦ z + s • eRe j) 0 := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds (by simpa using D.isOpen_A.mem_nhds hz)] with s hs
    have hsmul : z + s • eIm j = torusSmul tI (z + s • eRe j) := by
      ext m
      by_cases hmj : m = j
      · subst hmj
        simp only [Pi.add_apply, Pi.smul_apply, eIm, eRe, Pi.single_eq_same, hzj, zero_add,
          torusSmul_apply, tI, Function.update_self, Complex.real_smul, mul_one]
        change (s : ℂ) * Complex.I = Complex.I * (s : ℂ)
        ring
      · simp [torusSmul, tI, Function.update_of_ne hmj, eIm, eRe, Pi.single_eq_of_ne hmj]
    rw [hsmul, D.equivariant tI hs, torusSmul_apply]
    simp only [tI, Function.update_self]
    rfl
  have hd1 : HasDerivAt (fun s : ℝ ↦ Complex.I * D.f (z + s • eRe j) j)
      (Complex.I * dfDu D.f j j z) 0 :=
    HasDerivAt.const_mul Complex.I (D.hasDerivAt_f_eRe hz j j)
  exact (D.hasDerivAt_f_eIm hz j j).unique (hd1.congr_of_eventuallyEq hrel)

/-- Non-degeneracy of the diagonal real partial derivative at `z j = 0`: `∂f_j/∂u_j (z) ≠ 0`. -/
theorem dfDu_ne_zero_of_zero {z : Fin n → ℂ} (hz : z ∈ D.A) {j : Fin n} (hzj : z j = 0) :
    dfDu D.f j j z ≠ 0 := by
  intro hzero
  have hdv : dfDv D.f j j z = 0 := by rw [D.dfDv_eq_I_mul_dfDu_of_zero hz hzj, hzero, mul_zero]
  have hcomp_right : (fderiv ℝ D.f z).comp (fderiv ℝ D.fInv (D.f z)) =
      ContinuousLinearMap.id ℝ (Fin n → ℂ) := by
    have h1 : HasFDerivAt D.fInv (fderiv ℝ D.fInv (D.f z)) (D.f z) :=
      (D.symm.differentiableAt_f (D.mapsTo hz)).hasFDerivAt
    have h2 : HasFDerivAt D.f (fderiv ℝ D.f z) (D.fInv (D.f z)) := by
      rw [D.leftInvOn hz]
      exact (D.differentiableAt_f hz).hasFDerivAt
    have hcomp_deriv : HasFDerivAt (D.f ∘ D.fInv)
        ((fderiv ℝ D.f z).comp (fderiv ℝ D.fInv (D.f z))) (D.f z) := h2.comp (D.f z) h1
    have hid : (D.f ∘ D.fInv) =ᶠ[𝓝 (D.f z)] id := by
      filter_upwards [D.isOpen_B.mem_nhds (D.mapsTo hz)] with w hw
      exact D.rightInvOn hw
    exact hcomp_deriv.unique ((hasFDerivAt_id (D.f z)).congr_of_eventuallyEq hid)
  have hdecomp : ∀ v : Fin n → ℂ,
      v = ∑ k : Fin n, ((v k).re • eRe k + (v k).im • eIm k) := by
    intro v; ext m
    rw [Finset.sum_apply, Finset.sum_eq_single m]
    · simp [eRe, eIm, Complex.re_add_im]
    · intro k _ hkm; simp [eRe, eIm, Pi.single_eq_of_ne (Ne.symm hkm)]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hcoord_zero : ∀ v : Fin n → ℂ, (fderiv ℝ D.f z v) j = 0 := by
    intro v
    have hproj : (fderiv ℝ D.f z v) j = fderiv ℝ (fun w ↦ D.f w j) z v := by
      have h1 : HasFDerivAt (fun w ↦ D.f w j)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j).comp
            (fderiv ℝ D.f z)) z :=
        (hasFDerivAt_pi'.mp (D.differentiableAt_f hz).hasFDerivAt) j
      exact congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℂ ↦ L v)
        (h1.unique (D.differentiableAt_f_coord hz j).hasFDerivAt)
    rw [hproj, hdecomp v, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_add, map_smul, map_smul]
    change (v k).re • dfDu D.f j k z + (v k).im • dfDv D.f j k z = 0
    by_cases hkj : k = j
    · subst hkj; simp [hzero, hdv]
    · simp [D.dfDu_eq_zero_of_coord_zero_ne hz hzj hkj,
        D.dfDv_eq_zero_of_coord_zero_ne hz hzj hkj]
  have hsurj := congrArg (fun L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) ↦ (L (eRe j)) j) hcomp_right
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, eRe,
    Pi.single_eq_same] at hsurj
  rw [hcoord_zero] at hsurj
  exact zero_ne_one hsurj

/-- Angular derivative identity at `z = complexOfReal R`:
`R j * ∂f_j/∂v_j (R) = i * f_j(R)`. -/
theorem mul_dfDv_eq_I_mul_apply {R : Fin n → ℝ} (hR : R ∈ realSlice D.A) (j : Fin n) :
    (R j : ℂ) * dfDv D.f j j (complexOfReal R) = Complex.I * D.f (complexOfReal R) j := by
  let γ : ℝ → Fin n → ℂ := fun θ ↦
    torusSmul (Function.update 1 j (Circle.exp θ)) (complexOfReal R)
  have hγ0 : γ 0 = complexOfReal R := by
    ext m
    by_cases hmj : m = j
    · subst hmj; simp [γ, complexOfReal]
    · simp [γ, Function.update_of_ne hmj, complexOfReal]
  have hγ_deriv : HasDerivAt γ (R j • eIm j) 0 := by
    rw [hasDerivAt_pi]
    intro m
    by_cases hmj : m = j
    · subst hmj
      have hfun : (fun θ : ℝ ↦ γ θ m) =
          fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I) * (R m : ℂ) := by
        ext θ; simp [γ, complexOfReal, Circle.coe_exp]
      rw [hfun]
      simpa [eIm, Complex.real_smul, mul_comm] using
        HasDerivAt.mul_const hasDerivAt_cexp_mul_I_zero (R m : ℂ)
    · have hfun : (fun θ : ℝ ↦ γ θ m) = fun _ ↦ (R m : ℂ) := by
        ext θ; simp [γ, Function.update_of_ne hmj, complexOfReal]
      rw [hfun]
      simpa [eIm, Pi.single_eq_of_ne hmj] using hasDerivAt_const (0 : ℝ) (R m : ℂ)
  have hlhs : HasDerivAt (fun θ : ℝ ↦ D.f (γ θ) j)
      ((R j : ℂ) * dfDv D.f j j (complexOfReal R)) 0 := by
    have h1 : HasFDerivAt (fun w ↦ D.f w j) (fderiv ℝ (fun w ↦ D.f w j) (complexOfReal R))
        (γ 0) := by
      rw [hγ0]; exact (D.differentiableAt_f_coord hR j).hasFDerivAt
    have h2 := h1.comp_hasDerivAt 0 hγ_deriv
    have hval : (fderiv ℝ (fun w ↦ D.f w j) (complexOfReal R)) (R j • eIm j) =
        (R j : ℂ) * dfDv D.f j j (complexOfReal R) := by
      rw [map_smul, Complex.real_smul]; rfl
    rwa [hval] at h2
  have hrhs_eq : (fun θ : ℝ ↦ D.f (γ θ) j) =
      fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I) * D.f (complexOfReal R) j := by
    ext θ; rw [D.equivariant _ hR, torusSmul_apply]; simp [Circle.coe_exp]
  have hrhs : HasDerivAt (fun θ : ℝ ↦ D.f (γ θ) j)
      (Complex.I * D.f (complexOfReal R) j) 0 := by
    rw [hrhs_eq]
    exact HasDerivAt.mul_const hasDerivAt_cexp_mul_I_zero (D.f (complexOfReal R) j)
  exact hlhs.unique hrhs

/-- Key quotient formula for `R j ≠ 0`: `f_j(R) / R_j = -i * ∂f_j/∂v_j (R)`. -/
theorem apply_div_coord_eq_neg_I_mul_dfDv {R : Fin n → ℝ} (hR : R ∈ realSlice D.A)
    {j : Fin n} (hRj : R j ≠ 0) :
    D.f (complexOfReal R) j / (R j : ℂ) = -Complex.I * dfDv D.f j j (complexOfReal R) := by
  have h := D.mul_dfDv_eq_I_mul_apply hR j
  have hRjC : (R j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRj
  rw [div_eq_iff hRjC]
  calc D.f (complexOfReal R) j = (-Complex.I) * (Complex.I * D.f (complexOfReal R) j) := by
        simp [← mul_assoc]
    _ = (-Complex.I) * ((R j : ℂ) * dfDv D.f j j (complexOfReal R)) := by rw [h]
    _ = -Complex.I * dfDv D.f j j (complexOfReal R) * (R j : ℂ) := by ring

/-- Continuity of the `Circle`-valued phase map `phaseUnit D.f · j` on `nonnegSlice D.A`
(unconditional for arbitrary open `(Fin n → Circle)`-invariant `A, B ∋ 0`). -/
theorem continuousOn_phaseUnit (j : Fin n) :
    ContinuousOn (fun R ↦ phaseUnit D.f R j) (nonnegSlice D.A) := by
  intro R₀ hR₀
  by_cases hR₀j : R₀ j = 0
  · have hval0 : -Complex.I * dfDv D.f j j (complexOfReal R₀) =
        dfDu D.f j j (complexOfReal R₀) := by
      rw [D.dfDv_eq_I_mul_dfDu_of_zero hR₀.2 (by simp [hR₀j])]; simp [← mul_assoc]
    have hne0 : -Complex.I * dfDv D.f j j (complexOfReal R₀) ≠ 0 := by
      rw [hval0]; exact D.dfDu_ne_zero_of_zero hR₀.2 (by simp [hR₀j])
    have hq_cont : ContinuousWithinAt
        (fun R ↦ -Complex.I * dfDv D.f j j (complexOfReal R)) (nonnegSlice D.A) R₀ := by
      have hdv : ContinuousWithinAt (fun R ↦ dfDv D.f j j (complexOfReal R))
          (nonnegSlice D.A) R₀ :=
        (D.continuousOn_dfDv j j (complexOfReal R₀) hR₀.2).comp
          continuous_complexOfReal.continuousWithinAt (fun _ h ↦ h.2)
      exact continuousWithinAt_const.mul hdv
    have hnorm_cont : ContinuousWithinAt
        (fun R ↦ normalizeCircle (-Complex.I * dfDv D.f j j (complexOfReal R)))
        (nonnegSlice D.A) R₀ :=
      (continuousAt_normalizeCircle hne0).comp_continuousWithinAt
        (f := fun R ↦ -Complex.I * dfDv D.f j j (complexOfReal R)) hq_cont
    refine hnorm_cont.congr ?_ ?_
    · intro R hR
      by_cases hRj : R j = 0
      · simp only [phaseUnit, ite_eq_left_iff.mpr (fun h ↦ absurd hRj h)]
        congr 1
        rw [D.dfDv_eq_I_mul_dfDu_of_zero hR.2 (by simp [hRj])]; simp [← mul_assoc]
      · simp only [phaseUnit, ite_eq_right_iff.mpr (fun h ↦ absurd h hRj)]
        have hpos : 0 < R j := lt_of_le_of_ne (hR.1 j) (Ne.symm hRj)
        rw [← D.apply_div_coord_eq_neg_I_mul_dfDv hR.2 hRj]
        have hmul : (R j : ℂ) * (D.f (complexOfReal R) j / (R j : ℂ)) =
            D.f (complexOfReal R) j :=
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hRj)
        rw [← normalizeCircle_smul_pos hpos (w := D.f (complexOfReal R) j / (R j : ℂ)), hmul]
    · simp only [phaseUnit, ite_eq_left_iff.mpr (fun h ↦ absurd hR₀j h), hval0]
  · have hfk0 : D.f (complexOfReal R₀) j ≠ 0 := by
      intro h0; exact hR₀j (Complex.ofReal_eq_zero.mp ((D.apply_eq_zero_iff hR₀.2 j).mp h0))
    have hf_cont : ContinuousWithinAt (fun R ↦ D.f (complexOfReal R) j)
        (nonnegSlice D.A) R₀ :=
      (D.differentiableAt_f_coord hR₀.2 j).continuousAt.comp_continuousWithinAt
        (f := complexOfReal) continuous_complexOfReal.continuousWithinAt
    have hnorm_cont : ContinuousWithinAt
        (fun R ↦ normalizeCircle (D.f (complexOfReal R) j)) (nonnegSlice D.A) R₀ :=
      (continuousAt_normalizeCircle hfk0).comp_continuousWithinAt
        (f := fun R ↦ D.f (complexOfReal R) j) hf_cont
    have hev : (fun R ↦ phaseUnit D.f R j) =ᶠ[𝓝[nonnegSlice D.A] R₀]
        fun R ↦ normalizeCircle (D.f (complexOfReal R) j) := by
      have hopen : IsOpen {R : Fin n → ℝ | R j ≠ 0} := isOpen_ne.preimage (continuous_apply j)
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hR₀j)] with R hRj
      simp [phaseUnit, hRj]
    exact hnorm_cont.congr_of_eventuallyEq hev (by simp [phaseUnit, hR₀j])

/-- If `nonnegSlice D.A` is star-convex at `0` (in particular convex, as holds on `S_v^P ∩ ℝ^n_≥`
and on a convex polytope `P`), then each `phaseUnit D.f · j` lifts to a continuous real-valued
angle function `ψ_j : nonnegSlice D.A → ℝ`. -/
theorem exists_continuous_realPhase_of_starConvex (hstar : StarConvex ℝ 0 (nonnegSlice D.A)) :
    ∃ ψ : (nonnegSlice D.A) → Fin n → ℝ,
      Continuous ψ ∧
      ∀ (R : nonnegSlice D.A) (φ : Fin n → ℝ) (k : Fin n),
        D.f (fun j ↦ (R.1 j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I)) k =
          (radiusMap D.f R.1 k : ℂ) *
            Complex.exp (((φ k + ψ R k : ℝ) : ℂ) * Complex.I) := by
  have h0_mem : (0 : Fin n → ℝ) ∈ nonnegSlice D.A := by
    refine ⟨fun _ ↦ le_rfl, ?_⟩
    have : complexOfReal (0 : Fin n → ℝ) = 0 := by ext k; simp [complexOfReal]
    rw [this]; exact D.zero_mem_A
  have : ContractibleSpace (nonnegSlice D.A) := hstar.contractibleSpace ⟨0, h0_mem⟩
  have hlift : ∀ k : Fin n,
      ∃ θ : C(nonnegSlice D.A, ℝ),
        ∀ R : nonnegSlice D.A, Circle.exp (θ R) = phaseUnit D.f R.1 k := by
    intro k
    let phaseMap : C(nonnegSlice D.A, Circle) :=
      ⟨fun R ↦ phaseUnit D.f R.1 k, (D.continuousOn_phaseUnit k).domRestrict⟩
    have hnull : phaseMap.Nullhomotopic := by
      have h1 : ContinuousMap.Homotopic.Quotient.mk phaseMap =
          ContinuousMap.Homotopic.Quotient.mk (1 : C(nonnegSlice D.A, Circle)) :=
        Subsingleton.elim _ _
      exact ⟨1, ContinuousMap.Homotopic.Quotient.exact h1⟩
    exact ContinuousMap.hasPhaseLift_iff.mp
      (ContinuousMap.hasPhaseLift_iff_nullhomotopic.mpr hnull)
  choose θ hθ using hlift
  refine ⟨fun R k ↦ θ k R, continuous_pi fun k ↦ (θ k).continuous, fun R φ k ↦ ?_⟩
  rw [D.polar_representation_exp R.2 φ k, ← hθ k R, Circle.coe_exp,
    Complex.ofReal_add, add_mul, Complex.exp_add]

end TorusEquivC1Diffeo

end Papers.arxiv_2503_00446

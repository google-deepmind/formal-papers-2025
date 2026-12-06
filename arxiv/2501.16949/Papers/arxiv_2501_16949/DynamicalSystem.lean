module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruchi and Lalit Kumar Vashisht, "Frames for source recovery from non-uniform dynamical samples",
arXiv:2501.16949v1 (2025), https://arxiv.org/abs/2501.16949, DOI 10.1142/S0219691325500456.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2501_16949.MeasurementSpace
public import Papers.arxiv_2501_16949.Spectrum
public import Papers.arxiv_2501_16949.StrongRowConvergence

/-!
# Non-Uniform Discrete Dynamical Systems and Data Operators

Formalization of linear non-uniform discrete dynamical systems over the spectrum
`\Lambda = \{0, r / N\} + 2\mathbb{Z}` (`NonuniformIdx N r`), their finite-time and
infinite-time Bessel measurement data operators, and stable finite-time source recovery.

## Main declarations

- Affine orbits and linear non-uniform dynamical systems: `affineOrbit`, `affineOrbit_def`,
  `affineOrbit_zero`, `affineOrbit_succ`, `affineOrbit_add`, `affineOrbit_smul`,
  `affineOrbit_zero_state`, `affineOrbit_fixed`, `affineOrbit_eq_pow_add_sum`,
  `affineOrbit_sub_of_one_sub_eq`, `affineOrbit_eq_of_isUnit_one_sub`, `nonuniformState`,
  `nonuniformState_def`, `nonuniformState_posRay`, `nonuniformState_negRay`,
  `nonuniformState_evenPt_zero`, `nonuniformState_evenPt_neg_one`, `nonuniformState_evenPt_step`,
  `nonuniformState_shiftedPt_nonneg_step`, `nonuniformState_shiftedPt_neg_step`,
  `nonuniformState_unique`, `nonuniformState_fixed`, `norm_nonuniformState_le`,
  `nonuniformStateAtCLM`, `nonuniformStateAtCLM_def`, `nonuniformStateAtCLM_apply`.
- Finite-time and infinite-time data operators & stable recovery: `finiteDataCLM`,
  `finiteDataCLM_def`, `finiteDataCLM_apply_row`, `finiteDataCLM_apply_entry`,
  `finiteDataCLM_mem`, `sum_norm_sq_finiteDataCLM_le`, `IsStablyRecoverableFinite`,
  `isStablyRecoverableFinite_def`, `isStablyRecoverableFinite_iff`, `bddAbove_analysisCLM_norm`,
  `dataMatrixOfSeq`, `dataMatrixOfSeq_def`, `opRow_dataMatrixOfSeq`,
  `opMatrixEntry_dataMatrixOfSeq`, `dataMatrixOfSeq_mem_strongRowConvSubmodule`,
  `rowLimitCLM_dataMatrixOfSeq`.

## Source correspondence

From `main.tex` (`arXiv:2501.16949v1`, Section 3):

- Definition 3.1 & Eq. (3.1) (ll. 155–164): `affineOrbit`, `nonuniformState`,
  `nonuniformState_evenPt_step`, `nonuniformState_shiftedPt_nonneg_step`,
  `nonuniformState_shiftedPt_neg_step`, `nonuniformState_unique`.
- Time-space data matrix Eq. (3.2) (ll. 166–170) & Lemma 3.12 (Subsection 3.3, ll. 522–533):
  `finiteDataCLM`, `finiteDataCLM_mem`, `sum_norm_sq_finiteDataCLM_le`, `dataMatrixOfSeq`.
- Stable finite-time source recovery (Subsection 3.2, ll. 255–263): `IsStablyRecoverableFinite`.
- Lemma 3.18 (Subsection 3.4, ll. 1259–1297):
  `dataMatrixOfSeq_mem_strongRowConvSubmodule`.

## Formalization Notes

None.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_16949

/-! ### 1. Affine orbits and linear non-uniform discrete dynamical systems -/

section AffineOrbit

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Affine discrete orbit `n ↦ xₙ` starting at `x₀ = u` with step `xₙ₊₁ = A xₙ + w`. -/
@[expose, nolint defsWithUnderscore] def affineOrbit (A : H →L[ℂ] H) (u w : H) : ℕ → H
  | 0 => u
  | n + 1 => A (affineOrbit A u w n) + w

/-- Definitional equation for `affineOrbit`. -/
theorem affineOrbit_def (A : H →L[ℂ] H) (u w : H) :
    affineOrbit A u w = fun n ↦ Nat.rec u (fun _ y ↦ A y + w) n := by
  ext n
  induction n with
  | zero => rfl
  | succ n ih => simp [affineOrbit, ih]

/-- Initial condition `affineOrbit A u w 0 = u`. -/
@[simp, grind =] theorem affineOrbit_zero (A : H →L[ℂ] H) (u w : H) :
    affineOrbit A u w 0 = u := rfl

/-- Step recurrence `affineOrbit A u w (n + 1) = A (affineOrbit A u w n) + w`. -/
@[simp, grind =] theorem affineOrbit_succ (A : H →L[ℂ] H) (u w : H) (n : ℕ) :
    affineOrbit A u w (n + 1) = A (affineOrbit A u w n) + w := rfl

/-- Additivity of `affineOrbit` in the pair `(u, w)`. -/
theorem affineOrbit_add (A : H →L[ℂ] H) (u₁ u₂ w₁ w₂ : H) (n : ℕ) :
    affineOrbit A (u₁ + u₂) (w₁ + w₂) n = affineOrbit A u₁ w₁ n + affineOrbit A u₂ w₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [affineOrbit_succ, ih, map_add]
    abel

/-- Scalar homogeneity of `affineOrbit` in the pair `(u, w)`. -/
theorem affineOrbit_smul (A : H →L[ℂ] H) (c : ℂ) (u w : H) (n : ℕ) :
    affineOrbit A (c • u) (c • w) n = c • affineOrbit A u w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [affineOrbit_succ, ih, map_smul, smul_add]

/-- Zero-state orbit `affineOrbit A 0 0 n = 0`. -/
theorem affineOrbit_zero_state (A : H →L[ℂ] H) (n : ℕ) :
    affineOrbit A (0 : H) 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [affineOrbit_succ, ih]

/-- Fixed-point orbit `affineOrbit A u ((1 - A) u) n = u`. -/
theorem affineOrbit_fixed (A : H →L[ℂ] H) (u : H) (n : ℕ) :
    affineOrbit A u ((1 - A) u) n = u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [affineOrbit_succ, ih, sub_apply, one_apply_eq_self]
    abel

/-- Explicit power-sum expansion
`affineOrbit A u w n = (A ^ n) u + ∑ i ∈ Finset.range n, (A ^ i) w`. -/
theorem affineOrbit_eq_pow_add_sum (A : H →L[ℂ] H) (u w : H) (n : ℕ) :
    affineOrbit A u w n = (A ^ n) u + ∑ i ∈ Finset.range n, (A ^ i) w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [affineOrbit_succ, ih, map_add, map_sum, Finset.sum_range_succ']
    have hpow : A ((A ^ n) u) = (A ^ (n + 1)) u := by
      rw [pow_succ']
      rfl
    have hsum : ∑ i ∈ Finset.range n, A ((A ^ i) w) = ∑ i ∈ Finset.range n, (A ^ (i + 1)) w :=
      Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; rfl
    rw [hpow, hsum, pow_zero, one_apply_eq_self]
    abel

/-- Centered orbit decay identity: if `(1 - A) c = w`, then
`affineOrbit A u w n - c = (A ^ n) (u - c)`. -/
theorem affineOrbit_sub_of_one_sub_eq (A : H →L[ℂ] H) {c u w : H} (hc : (1 - A) c = w) (n : ℕ) :
    affineOrbit A u w n - c = (A ^ n) (u - c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hAc : A c + w = c := by
      rw [← hc, sub_apply, one_apply_eq_self]
      abel
    calc affineOrbit A u w (n + 1) - c
        = A (affineOrbit A u w n) + w - c := rfl
      _ = A (affineOrbit A u w n - c) + (A c + w - c) := by rw [map_sub]; abel
      _ = A ((A ^ n) (u - c)) := by rw [ih, hAc, sub_self, add_zero]
      _ = (A ^ (n + 1)) (u - c) := by rw [pow_succ']; rfl

/-- Explicit resolvent representation when `1 - A` is invertible (`hu : IsUnit (1 - A)`):
`affineOrbit A u w n = (A ^ n) u + (1 - A ^ n) ((hu.unit⁻¹ : (H →L[ℂ] H)ˣ).1 w)`. -/
theorem affineOrbit_eq_of_isUnit_one_sub (A : H →L[ℂ] H) {u w : H} (hu : IsUnit (1 - A)) (n : ℕ) :
    affineOrbit A u w n = (A ^ n) u + (1 - A ^ n) ((hu.unit⁻¹ : (H →L[ℂ] H)ˣ).1 w) := by
  let c : H := (hu.unit⁻¹ : (H →L[ℂ] H)ˣ).1 w
  have hc : (1 - A) c = w := by
    change ((1 - A) * (hu.unit⁻¹ : (H →L[ℂ] H)ˣ).1) w = w
    have hmul : (1 - A) * (hu.unit⁻¹ : (H →L[ℂ] H)ˣ).1 = 1 := by simp
    rw [hmul, one_apply_eq_self]
  have hsub := affineOrbit_sub_of_one_sub_eq A (u := u) hc n
  calc affineOrbit A u w n
      = (affineOrbit A u w n - c) + c := (sub_add_cancel _ _).symm
    _ = (A ^ n) (u - c) + c := by rw [hsub]
    _ = (A ^ n) u + (c - (A ^ n) c) := by rw [map_sub]; abel
    _ = (A ^ n) u + (1 - A ^ n) c := by rw [sub_apply, one_apply_eq_self]

end AffineOrbit

section LinearNonuniformSystem

variable {N r : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The `l`-th state of the linear non-uniform discrete dynamical system with operator `A`,
initial states `x0`, `xNeg2`, and source term `w`. Defined via `posRay`/`negRay` so that
nonnegative indices evolve forward along `affineOrbit A x0 w` and negative indices evolve
backward along `affineOrbit A xNeg2 w`. -/
@[expose, nolint defsWithUnderscore]
def nonuniformState (A : H →L[ℂ] H) (x0 xNeg2 w : H) (l : NonuniformIdx N r) : H := by
  classical
  exact if hpos : ∃ n : ℕ, posRay N r n = l then
    affineOrbit A x0 w (Classical.choose hpos)
  else
    if hneg : ∃ n : ℕ, negRay N r n = l then
      affineOrbit A xNeg2 w (Classical.choose hneg)
    else 0

/-- Definitional formula for `nonuniformState`. -/
theorem nonuniformState_def (A : H →L[ℂ] H) (x0 xNeg2 w : H) (l : NonuniformIdx N r) :
    nonuniformState A x0 xNeg2 w l =
      let _ := Classical.propDecidable
      if hpos : ∃ n : ℕ, posRay N r n = l then
        affineOrbit A x0 w (Classical.choose hpos)
      else
        if hneg : ∃ n : ℕ, negRay N r n = l then
          affineOrbit A xNeg2 w (Classical.choose hneg)
        else 0 := by
  classical
  rfl

/-- Evaluation of `nonuniformState` along the positive ray `posRay N r n`. -/
@[grind =] theorem nonuniformState_posRay (h : IsNonuniformParam N r)
    (A : H →L[ℂ] H) (x0 xNeg2 w : H) (n : ℕ) :
    nonuniformState A x0 xNeg2 w (posRay N r n) = affineOrbit A x0 w n := by
  classical
  have hpos : ∃ m : ℕ, posRay N r m = posRay N r n := ⟨n, rfl⟩
  rw [nonuniformState_def, dite_eq_left hpos]
  congr 1
  exact posRay_injective h (Classical.choose_spec hpos)

/-- Evaluation of `nonuniformState` along the negative ray `negRay N r n`. -/
@[grind =] theorem nonuniformState_negRay (h : IsNonuniformParam N r)
    (A : H →L[ℂ] H) (x0 xNeg2 w : H) (n : ℕ) :
    nonuniformState A x0 xNeg2 w (negRay N r n) = affineOrbit A xNeg2 w n := by
  classical
  have hnot : ¬ ∃ m : ℕ, posRay N r m = negRay N r n := by
    rintro ⟨m, hm⟩
    exact posRay_ne_negRay h m n hm
  have hneg : ∃ m : ℕ, negRay N r m = negRay N r n := ⟨n, rfl⟩
  rw [nonuniformState_def, dite_eq_right hnot, dite_eq_left hneg]
  congr 1
  exact negRay_injective h (Classical.choose_spec hneg)

/-- Initial state at `0 = evenPt N r 0`. -/
@[grind =] theorem nonuniformState_evenPt_zero (h : IsNonuniformParam N r)
    (A : H →L[ℂ] H) (x0 xNeg2 w : H) :
    nonuniformState A x0 xNeg2 w (evenPt N r 0) = x0 := by
  have h0 : evenPt N r 0 = posRay N r 0 := by simpa using (posRay_two_mul N r 0).symm
  rw [h0, nonuniformState_posRay h, affineOrbit_zero]

/-- Initial state at `-2 = evenPt N r (-1)`. -/
@[grind =] theorem nonuniformState_evenPt_neg_one (h : IsNonuniformParam N r)
    (A : H →L[ℂ] H) (x0 xNeg2 w : H) :
    nonuniformState A x0 xNeg2 w (evenPt N r (-1)) = xNeg2 := by
  have hneg1 : evenPt N r (-1) = negRay N r 0 := by simpa using (negRay_two_mul N r 0).symm
  rw [hneg1, nonuniformState_negRay h, affineOrbit_zero]

/-- First recurrence law of the non-uniform discrete dynamical system:
for every `k : ℤ`, `x_{2k + r/N} = A x_{2k} + w`. -/
theorem nonuniformState_evenPt_step (h : IsNonuniformParam N r)
    (A : H →L[ℂ] H) (x0 xNeg2 w : H) (k : ℤ) :
    nonuniformState A x0 xNeg2 w (shiftedPt N r k) =
      A (nonuniformState A x0 xNeg2 w (evenPt N r k)) + w := by
  by_cases hk : 0 ≤ k
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk
    subst hm
    rw [← posRay_two_mul_add_one N r m, ← posRay_two_mul N r m,
      nonuniformState_posRay h, nonuniformState_posRay h, affineOrbit_succ]
  · have hkm : k = -(((-k - 1).toNat : ℤ) + 1) := by omega
    rw [hkm, ← negRay_two_mul_add_one N r (-k - 1).toNat, ← negRay_two_mul N r (-k - 1).toNat,
      nonuniformState_negRay h, nonuniformState_negRay h, affineOrbit_succ]

/-- Second recurrence law of the non-uniform discrete dynamical system:
for `0 ≤ k`, `x_{2(k + 1)} = A x_{2k + r/N} + w`. -/
theorem nonuniformState_shiftedPt_nonneg_step (h : IsNonuniformParam N r)
    (A : H →L[ℂ] H) (x0 xNeg2 w : H) {k : ℤ} (hk : 0 ≤ k) :
    nonuniformState A x0 xNeg2 w (evenPt N r (k + 1)) =
      A (nonuniformState A x0 xNeg2 w (shiftedPt N r k)) + w := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk
  subst hm
  have hcast : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, ← posRay_two_mul N r (m + 1), ← posRay_two_mul_add_one N r m,
    nonuniformState_posRay h, nonuniformState_posRay h,
    show 2 * (m + 1) = 2 * m + 1 + 1 by omega, affineOrbit_succ]

/-- Third recurrence law of the non-uniform discrete dynamical system:
for `k < 0`, `x_{2(k - 1)} = A x_{2k + r/N} + w`. -/
theorem nonuniformState_shiftedPt_neg_step (h : IsNonuniformParam N r)
    (A : H →L[ℂ] H) (x0 xNeg2 w : H) {k : ℤ} (hk : k < 0) :
    nonuniformState A x0 xNeg2 w (evenPt N r (k - 1)) =
      A (nonuniformState A x0 xNeg2 w (shiftedPt N r k)) + w := by
  set m : ℕ := (-k - 1).toNat
  have hk_eq : k = -((m : ℤ) + 1) := by omega
  have hkm1_eq : k - 1 = -(((m + 1 : ℕ) : ℤ) + 1) := by omega
  rw [hkm1_eq, hk_eq, ← negRay_two_mul N r (m + 1), ← negRay_two_mul_add_one N r m,
    nonuniformState_negRay h, nonuniformState_negRay h,
    show 2 * (m + 1) = 2 * m + 1 + 1 by omega, affineOrbit_succ]

/-- Uniqueness of solutions to the linear non-uniform discrete dynamical system given initial states
`x0`, `xNeg2`, forcing term `w`, and the three branch recurrences. -/
theorem nonuniformState_unique (h : IsNonuniformParam N r) (A : H →L[ℂ] H)
    (x0 xNeg2 w : H) {x : NonuniformIdx N r → H}
    (hx0 : x (evenPt N r 0) = x0)
    (hxneg : x (evenPt N r (-1)) = xNeg2)
    (heven : ∀ k : ℤ, x (shiftedPt N r k) = A (x (evenPt N r k)) + w)
    (hpos : ∀ k : ℤ, 0 ≤ k → x (evenPt N r (k + 1)) = A (x (shiftedPt N r k)) + w)
    (hneg : ∀ k : ℤ, k < 0 → x (evenPt N r (k - 1)) = A (x (shiftedPt N r k)) + w) :
    x = nonuniformState A x0 xNeg2 w := by
  have hpos_ray : ∀ n : ℕ, x (posRay N r n) = affineOrbit A x0 w n := fun n ↦ by
    induction n with
    | zero =>
      have h0 : posRay N r 0 = evenPt N r 0 := by simpa using posRay_two_mul N r 0
      rw [h0, hx0, affineOrbit_zero]
    | succ n ih =>
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hsucc : posRay N r (2 * m + 1) = shiftedPt N r m := posRay_two_mul_add_one N r m
        have hcur : posRay N r (2 * m) = evenPt N r m := posRay_two_mul N r m
        rw [hsucc, heven m, ← hcur, ih, affineOrbit_succ]
      · have hsucc : posRay N r (2 * m + 1 + 1) = evenPt N r ((m : ℤ) + 1) := by
          rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, posRay_two_mul]
          push_cast; rfl
        have hcur : posRay N r (2 * m + 1) = shiftedPt N r m := posRay_two_mul_add_one N r m
        rw [hsucc, hpos m (Int.natCast_nonneg m), ← hcur, ih]
        rfl
  have hneg_ray : ∀ n : ℕ, x (negRay N r n) = affineOrbit A xNeg2 w n := fun n ↦ by
    induction n with
    | zero =>
      have hneg1 : negRay N r 0 = evenPt N r (-1) := by simpa using negRay_two_mul N r 0
      rw [hneg1, hxneg, affineOrbit_zero]
    | succ n ih =>
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hsucc : negRay N r (2 * m + 1) = shiftedPt N r (-((m : ℤ) + 1)) :=
          negRay_two_mul_add_one N r m
        have hcur : negRay N r (2 * m) = evenPt N r (-((m : ℤ) + 1)) := negRay_two_mul N r m
        rw [hsucc, heven (-((m : ℤ) + 1)), ← hcur, ih, affineOrbit_succ]
      · have hsucc : negRay N r (2 * m + 1 + 1) = evenPt N r (-((m : ℤ) + 1) - 1) := by
          rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, negRay_two_mul, evenPt_inj]
          omega
        have hcur : negRay N r (2 * m + 1) = shiftedPt N r (-((m : ℤ) + 1)) :=
          negRay_two_mul_add_one N r m
        rw [hsucc, hneg (-((m : ℤ) + 1)) (by omega), ← hcur, ih]
        rfl
  ext l
  rcases exists_posRay_or_negRay l with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [hpos_ray n, nonuniformState_posRay h]
  · rw [hneg_ray n, nonuniformState_negRay h]

/-- Stationary solution of the linear non-uniform system when `x0 = xNeg2` and `w = (1 - A) x0`. -/
theorem nonuniformState_fixed (h : IsNonuniformParam N r) (A : H →L[ℂ] H)
    (x0 : H) (l : NonuniformIdx N r) :
    nonuniformState A x0 x0 ((1 - A) x0) l = x0 := by
  rcases exists_posRay_or_negRay l with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [nonuniformState_posRay h, affineOrbit_fixed]
  · rw [nonuniformState_negRay h, affineOrbit_fixed]

private lemma opNorm_pow_le_local (A : H →L[ℂ] H) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  induction k with
  | zero =>
    have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := by
      simpa only [ContinuousLinearMap.one_def] using
        ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H)
    simpa only [pow_zero] using h1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ih le_rfl (norm_nonneg A) (pow_nonneg (norm_nonneg A) k))

private lemma norm_affineOrbit_le (A : H →L[ℂ] H) (u w : H) (n : ℕ) :
    ‖affineOrbit A u w n‖ ≤ (∑ i ∈ Finset.range (n + 1), ‖A‖ ^ i) * (‖u‖ + ‖w‖) := by
  rw [affineOrbit_eq_pow_add_sum]
  have h1 : ‖(A ^ n) u‖ ≤ ‖A‖ ^ n * ‖u‖ :=
    (ContinuousLinearMap.le_opNorm (A ^ n) u).trans
      (mul_le_mul_of_nonneg_right (opNorm_pow_le_local A n) (norm_nonneg u))
  have h2 : ‖∑ i ∈ Finset.range n, (A ^ i) w‖ ≤ (∑ i ∈ Finset.range n, ‖A‖ ^ i) * ‖w‖ := by
    calc ‖∑ i ∈ Finset.range n, (A ^ i) w‖
        ≤ ∑ i ∈ Finset.range n, ‖(A ^ i) w‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range n, ‖A‖ ^ i * ‖w‖ := Finset.sum_le_sum fun i _ ↦
          ((A ^ i).le_opNorm w).trans
            (mul_le_mul_of_nonneg_right (opNorm_pow_le_local A i) (norm_nonneg w))
      _ = (∑ i ∈ Finset.range n, ‖A‖ ^ i) * ‖w‖ := (Finset.sum_mul _ _ _).symm
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range n, ‖A‖ ^ i :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg A) _
  have hle_n : ‖A‖ ^ n ≤ ∑ i ∈ Finset.range (n + 1), ‖A‖ ^ i :=
    Finset.single_le_sum (f := fun i ↦ ‖A‖ ^ i)
      (fun _ _ ↦ pow_nonneg (norm_nonneg A) _) (Finset.self_mem_range_succ n)
  have hle_sum : ∑ i ∈ Finset.range n, ‖A‖ ^ i ≤ ∑ i ∈ Finset.range (n + 1), ‖A‖ ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
      fun _ _ _ ↦ pow_nonneg (norm_nonneg A) _
  calc ‖(A ^ n) u + ∑ i ∈ Finset.range n, (A ^ i) w‖
      ≤ ‖(A ^ n) u‖ + ‖∑ i ∈ Finset.range n, (A ^ i) w‖ := norm_add_le _ _
    _ ≤ ‖A‖ ^ n * ‖u‖ + (∑ i ∈ Finset.range n, ‖A‖ ^ i) * ‖w‖ := add_le_add h1 h2
    _ ≤ (∑ i ∈ Finset.range (n + 1), ‖A‖ ^ i) * ‖u‖ +
          (∑ i ∈ Finset.range (n + 1), ‖A‖ ^ i) * ‖w‖ := by gcongr
    _ = (∑ i ∈ Finset.range (n + 1), ‖A‖ ^ i) * (‖u‖ + ‖w‖) := by ring

/-- Pointwise operator-style norm bound on `nonuniformState A p.1 p.2.1 p.2.2 l` in terms of
`‖p‖` on `H × H × H`. -/
lemma norm_nonuniformState_le (h : IsNonuniformParam N r) (A : H →L[ℂ] H)
    (l : NonuniformIdx N r) :
    ∃ C ≥ 0, ∀ p : H × H × H,
      ‖nonuniformState A p.1 p.2.1 p.2.2 l‖ ≤ C * ‖p‖ := by
  rcases exists_posRay_or_negRay l with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · refine ⟨2 * ∑ i ∈ Finset.range (n + 1), ‖A‖ ^ i,
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg A) _),
        fun p ↦ ?_⟩
    rw [nonuniformState_posRay h]
    have hp1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
    have hp3 : ‖p.2.2‖ ≤ ‖p‖ := (norm_snd_le p.2).trans (norm_snd_le p)
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (n + 1), ‖A‖ ^ i :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg A) _
    calc ‖affineOrbit A p.1 p.2.2 n‖
        ≤ (∑ i ∈ Finset.range (n + 1), ‖A‖ ^ i) * (‖p.1‖ + ‖p.2.2‖) :=
          norm_affineOrbit_le A p.1 p.2.2 n
      _ ≤ (∑ i ∈ Finset.range (n + 1), ‖A‖ ^ i) * (‖p‖ + ‖p‖) := by gcongr
      _ = (2 * ∑ i ∈ Finset.range (n + 1), ‖A‖ ^ i) * ‖p‖ := by ring
  · refine ⟨2 * ∑ i ∈ Finset.range (n + 1), ‖A‖ ^ i,
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg A) _),
        fun p ↦ ?_⟩
    rw [nonuniformState_negRay h]
    have hp2 : ‖p.2.1‖ ≤ ‖p‖ := (norm_fst_le p.2).trans (norm_snd_le p)
    have hp3 : ‖p.2.2‖ ≤ ‖p‖ := (norm_snd_le p.2).trans (norm_snd_le p)
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (n + 1), ‖A‖ ^ i :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg A) _
    calc ‖affineOrbit A p.2.1 p.2.2 n‖
        ≤ (∑ i ∈ Finset.range (n + 1), ‖A‖ ^ i) * (‖p.2.1‖ + ‖p.2.2‖) :=
          norm_affineOrbit_le A p.2.1 p.2.2 n
      _ ≤ (∑ i ∈ Finset.range (n + 1), ‖A‖ ^ i) * (‖p‖ + ‖p‖) := by gcongr
      _ = (2 * ∑ i ∈ Finset.range (n + 1), ‖A‖ ^ i) * ‖p‖ := by ring

/-- The state map `(x0, xNeg2, w) ↦ nonuniformState A x0 xNeg2 w l` at each
`l : NonuniformIdx N r` as a continuous linear map `(H × H × H) →L[ℂ] H`. -/
@[expose, nolint defsWithUnderscore]
def nonuniformStateAtCLM (h : IsNonuniformParam N r) (A : H →L[ℂ] H)
    (l : NonuniformIdx N r) : (H × H × H) →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ nonuniformState A p.1 p.2.1 p.2.2 l
      map_add' := fun p q ↦ by
        rcases exists_posRay_or_negRay l with ⟨n, rfl⟩ | ⟨n, rfl⟩
        · simp only [nonuniformState_posRay h, Prod.fst_add, Prod.snd_add]
          exact affineOrbit_add A p.1 q.1 p.2.2 q.2.2 n
        · simp only [nonuniformState_negRay h, Prod.fst_add, Prod.snd_add]
          exact affineOrbit_add A p.2.1 q.2.1 p.2.2 q.2.2 n
      map_smul' := fun c p ↦ by
        rcases exists_posRay_or_negRay l with ⟨n, rfl⟩ | ⟨n, rfl⟩
        · simp only [nonuniformState_posRay h, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
          exact affineOrbit_smul A c p.1 p.2.2 n
        · simp only [nonuniformState_negRay h, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
          exact affineOrbit_smul A c p.2.1 p.2.2 n }
    (Classical.choose (norm_nonuniformState_le h A l))
    (Classical.choose_spec (norm_nonuniformState_le h A l)).2

/-- Definitional formula for `nonuniformStateAtCLM`. -/
theorem nonuniformStateAtCLM_def (h : IsNonuniformParam N r) (A : H →L[ℂ] H)
    (l : NonuniformIdx N r) (p : H × H × H) :
    nonuniformStateAtCLM h A l p = nonuniformState A p.1 p.2.1 p.2.2 l := rfl

/-- Pointwise evaluation of `nonuniformStateAtCLM`. -/
@[simp, grind =] theorem nonuniformStateAtCLM_apply (h : IsNonuniformParam N r) (A : H →L[ℂ] H)
    (l : NonuniformIdx N r) (x0 xNeg2 w : H) :
    nonuniformStateAtCLM h A l (x0, xNeg2, w) = nonuniformState A x0 xNeg2 w l := rfl

end LinearNonuniformSystem

/-! ### 2. Finite-time and infinite-time data operators -/

section DataOperators

variable {N r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section FiniteData

/-- Finite-time data operator `(x0, xNeg2, w) ↦ (l ↦ hg.analysisCLM (x_l))` mapping into
`FiniteRowSpace (NonuniformIdx N r) (finWindow N r K)`. -/
@[expose, nolint defsWithUnderscore]
def finiteDataCLM (h : IsNonuniformParam N r) (A : H →L[ℂ] H)
    {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β) (K : ℕ) :
    (H × H × H) →L[ℂ] FiniteRowSpace (NonuniformIdx N r) (finWindow N r K) :=
  ((PiLp.continuousLinearEquiv 1 ℂ
    (fun _ : finWindow N r K ↦ lp (fun _ : NonuniformIdx N r ↦ ℂ) 2)).symm :
      (finWindow N r K → lp (fun _ : NonuniformIdx N r ↦ ℂ) 2) →L[ℂ]
        FiniteRowSpace (NonuniformIdx N r) (finWindow N r K)).comp
    (ContinuousLinearMap.pi fun l : finWindow N r K ↦
      hg.analysisCLM.comp (nonuniformStateAtCLM h A l.1))

/-- Definitional characterization of `finiteDataCLM`. -/
theorem finiteDataCLM_def (h : IsNonuniformParam N r) (A : H →L[ℂ] H)
    {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β) (K : ℕ)
    (x0 xNeg2 w : H) (l : finWindow N r K) :
    finiteDataCLM h A hg K (x0, xNeg2, w) l = hg.analysisCLM (nonuniformState A x0 xNeg2 w l.1) :=
  rfl

/-- Row evaluation of `finiteDataCLM`. -/
@[simp, grind =] theorem finiteDataCLM_apply_row (h : IsNonuniformParam N r) (A : H →L[ℂ] H)
    {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β) (K : ℕ)
    (x0 xNeg2 w : H) (l : finWindow N r K) :
    finiteDataCLM h A hg K (x0, xNeg2, w) l = hg.analysisCLM (nonuniformState A x0 xNeg2 w l.1) :=
  rfl

/-- Matrix entry `(l, j)` of `finiteDataCLM h A hg K (x0, xNeg2, w)`. -/
@[grind =] theorem finiteDataCLM_apply_entry (h : IsNonuniformParam N r) (A : H →L[ℂ] H)
    {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β) (K : ℕ)
    (x0 xNeg2 w : H) (l : finWindow N r K) (j : NonuniformIdx N r) :
    finiteDataCLM h A hg K (x0, xNeg2, w) l j = ⟪g j, nonuniformState A x0 xNeg2 w l.1⟫_ℂ := by
  rw [finiteDataCLM_apply_row, IsBesselFamily.analysisCLM_apply]

/-- **Finite-time data membership and rowwise Bessel bound**:
for each `l ∈ finWindow N r K`, the row `j ↦ ⟪g j, x_l⟫_ℂ` belongs to `ℓ²(Λ)` with squared norm
bounded by `β * ‖x_l‖ ^ 2`. -/
theorem finiteDataCLM_mem (h : IsNonuniformParam N r) (A : H →L[ℂ] H)
    {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β) (K : ℕ)
    (x0 xNeg2 w : H) (l : finWindow N r K) :
    Memℓp (fun j ↦ ⟪g j, nonuniformState A x0 xNeg2 w l.1⟫_ℂ) 2 ∧
      ‖finiteDataCLM h A hg K (x0, xNeg2, w) l‖ ^ 2 ≤
        β * ‖nonuniformState A x0 xNeg2 w l.1‖ ^ 2 := by
  refine ⟨hg.memℓp _, ?_⟩
  rw [finiteDataCLM_apply_row, hg.norm_analysisCLM_apply_sq]
  exact hg.tsum_le _

/-- **Finite-time total Bessel energy bound**:
`∑ l : finWindow N r K, ‖finiteDataCLM h A hg K (x0, xNeg2, w) l‖ ^ 2 ≤
  β * ∑ l : finWindow N r K, ‖nonuniformState A x0 xNeg2 w l.1‖ ^ 2`. -/
theorem sum_norm_sq_finiteDataCLM_le (h : IsNonuniformParam N r) (A : H →L[ℂ] H)
    {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β) (K : ℕ)
    (x0 xNeg2 w : H) :
    ∑ l : finWindow N r K, ‖finiteDataCLM h A hg K (x0, xNeg2, w) l‖ ^ 2 ≤
      β * ∑ l : finWindow N r K, ‖nonuniformState A x0 xNeg2 w l.1‖ ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ ↦ (finiteDataCLM_mem h A hg K x0 xNeg2 w l).2

/-- Stable source recovery in finitely many time iterations `[2K]`:
there exists a bounded linear reconstruction map
`R : FiniteRowSpace (NonuniformIdx N r) (finWindow N r K) →L[ℂ] H`
recovering every `w ∈ W` from `finiteDataCLM h A hg K (x0, xNeg2, w.1)` uniformly over all
initial states `x0, xNeg2 ∈ H`. -/
@[expose, nolint defsWithUnderscore]
def IsStablyRecoverableFinite (h : IsNonuniformParam N r) (A : H →L[ℂ] H)
    (W : Submodule ℂ H) {g : NonuniformIdx N r → H} {β : ℝ}
    (hg : IsBesselFamily ℂ g β) (K : ℕ) : Prop :=
  ∃ R : FiniteRowSpace (NonuniformIdx N r) (finWindow N r K) →L[ℂ] H,
    ∀ (x0 xNeg2 : H) (w : W), R (finiteDataCLM h A hg K (x0, xNeg2, w.1)) = w.1

/-- Definitional equation for `IsStablyRecoverableFinite`. -/
theorem isStablyRecoverableFinite_def (h : IsNonuniformParam N r) (A : H →L[ℂ] H)
    (W : Submodule ℂ H) {g : NonuniformIdx N r → H} {β : ℝ}
    (hg : IsBesselFamily ℂ g β) (K : ℕ) :
    IsStablyRecoverableFinite h A W hg K =
      (∃ R : FiniteRowSpace (NonuniformIdx N r) (finWindow N r K) →L[ℂ] H,
        ∀ (x0 xNeg2 : H) (w : W), R (finiteDataCLM h A hg K (x0, xNeg2, w.1)) = w.1) := rfl

/-- Characterization of `IsStablyRecoverableFinite`. -/
@[simp, grind =] theorem isStablyRecoverableFinite_iff (h : IsNonuniformParam N r)
    (A : H →L[ℂ] H) (W : Submodule ℂ H) {g : NonuniformIdx N r → H} {β : ℝ}
    (hg : IsBesselFamily ℂ g β) (K : ℕ) :
    IsStablyRecoverableFinite h A W hg K ↔
      ∃ R : FiniteRowSpace (NonuniformIdx N r) (finWindow N r K) →L[ℂ] H,
        ∀ (x0 xNeg2 : H) (w : W), R (finiteDataCLM h A hg K (x0, xNeg2, w.1)) = w.1 := Iff.rfl

end FiniteData

section InfiniteData

/-- If `x : ι → H` has bounded norms and `g : ι → H` is a `β`-Bessel family, then the row norms
`‖hg.analysisCLM (x l)‖` are bounded above. -/
lemma bddAbove_analysisCLM_norm {ι : Type*}
    {g : ι → H} {β : ℝ} (hg : IsBesselFamily ℂ g β) (x : ι → H)
    (hbdd : BddAbove (Set.range fun l ↦ ‖x l‖)) :
    BddAbove (Set.range fun l ↦ ‖hg.analysisCLM (x l)‖) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨√β * max M 0, ?_⟩
  rintro _ ⟨l, rfl⟩
  have hx_le : ‖x l‖ ≤ max M 0 := (hM ⟨l, rfl⟩).trans (le_max_left M 0)
  calc ‖hg.analysisCLM (x l)‖
      ≤ ‖hg.analysisCLM‖ * ‖x l‖ := hg.analysisCLM.le_opNorm _
    _ ≤ √β * max M 0 := mul_le_mul hg.norm_analysisCLM_le hx_le (norm_nonneg _) (Real.sqrt_nonneg β)

/-- Doubly infinite data matrix operator `[⟪g_j, x_l⟫_ℂ]_{l, j ∈ Λ}` as a bounded linear operator
`ℓ²(Λ) →L[ℂ] ℓ^∞(Λ)` constructed from any norm-bounded state family `x : NonuniformIdx N r → H`. -/
@[expose, nolint defsWithUnderscore]
def dataMatrixOfSeq {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β)
    (x : NonuniformIdx N r → H) (hbdd : BddAbove (Set.range fun l ↦ ‖x l‖)) :
    lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ] lp (fun _ : NonuniformIdx N r ↦ ℂ) ⊤ :=
  boundedRowOpOfRows (fun l ↦ hg.analysisCLM (x l)) (bddAbove_analysisCLM_norm hg x hbdd)

/-- Definitional formula for `dataMatrixOfSeq`. -/
theorem dataMatrixOfSeq_def {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β)
    (x : NonuniformIdx N r → H) (hbdd : BddAbove (Set.range fun l ↦ ‖x l‖)) :
    dataMatrixOfSeq hg x hbdd =
      boundedRowOpOfRows (fun l ↦ hg.analysisCLM (x l)) (bddAbove_analysisCLM_norm hg x hbdd) :=
  rfl

/-- Each row of `dataMatrixOfSeq hg x hbdd` equals `hg.analysisCLM (x l)`. -/
@[simp, grind =] theorem opRow_dataMatrixOfSeq {g : NonuniformIdx N r → H} {β : ℝ}
    (hg : IsBesselFamily ℂ g β) (x : NonuniformIdx N r → H)
    (hbdd : BddAbove (Set.range fun l ↦ ‖x l‖)) (l : NonuniformIdx N r) :
    opRow (dataMatrixOfSeq hg x hbdd) l = hg.analysisCLM (x l) :=
  opRow_boundedRowOpOfRows _ _ l

/-- Entry `(l, j)` of `dataMatrixOfSeq hg x hbdd` equals `⟪g j, x l⟫_ℂ`. -/
@[simp, grind =] theorem opMatrixEntry_dataMatrixOfSeq {g : NonuniformIdx N r → H} {β : ℝ}
    (hg : IsBesselFamily ℂ g β) (x : NonuniformIdx N r → H)
    (hbdd : BddAbove (Set.range fun l ↦ ‖x l‖)) (l j : NonuniformIdx N r) :
    opMatrixEntry (dataMatrixOfSeq hg x hbdd) l j = ⟪g j, x l⟫_ℂ := by
  simp [dataMatrixOfSeq_def]

/-- **Strong row convergence of convergent-state data matrices**:
if `x l → s` along `cofinite` in `H`, then `dataMatrixOfSeq hg x hbdd ∈ strongRowConvSubmodule`. -/
theorem dataMatrixOfSeq_mem_strongRowConvSubmodule {g : NonuniformIdx N r → H} {β : ℝ}
    (hg : IsBesselFamily ℂ g β) (x : NonuniformIdx N r → H)
    (hbdd : BddAbove (Set.range fun l ↦ ‖x l‖)) {s : H}
    (hx : Tendsto x cofinite (𝓝 s)) :
    dataMatrixOfSeq hg x hbdd ∈ strongRowConvSubmodule (NonuniformIdx N r) := by
  refine mem_strongRowConvSubmodule_iff.mpr ⟨hg.analysisCLM s, ?_⟩
  have hrow : opRow (dataMatrixOfSeq hg x hbdd) = fun l ↦ hg.analysisCLM (x l) :=
    funext (opRow_dataMatrixOfSeq hg x hbdd)
  rw [hrow]
  exact (hg.analysisCLM.continuous.tendsto s).comp hx

/-- The `cofinite` row limit of `dataMatrixOfSeq hg x hbdd` equals `hg.analysisCLM s` whenever
`x l → s` along `cofinite`. -/
theorem rowLimitCLM_dataMatrixOfSeq {g : NonuniformIdx N r → H} {β : ℝ}
    (hg : IsBesselFamily ℂ g β) (x : NonuniformIdx N r → H)
    (hbdd : BddAbove (Set.range fun l ↦ ‖x l‖)) {s : H}
    (hx : Tendsto x cofinite (𝓝 s)) :
    rowLimitCLM (NonuniformIdx N r)
      ⟨dataMatrixOfSeq hg x hbdd, dataMatrixOfSeq_mem_strongRowConvSubmodule hg x hbdd hx⟩ =
        hg.analysisCLM s := by
  refine rowLimitCLM_eq_of_tendsto ?_
  have hrow : opRow (dataMatrixOfSeq hg x hbdd) = fun l ↦ hg.analysisCLM (x l) :=
    funext (opRow_dataMatrixOfSeq hg x hbdd)
  rw [hrow]
  exact (hg.analysisCLM.continuous.tendsto s).comp hx

end InfiniteData

end DataOperators

end Papers.arxiv_2501_16949

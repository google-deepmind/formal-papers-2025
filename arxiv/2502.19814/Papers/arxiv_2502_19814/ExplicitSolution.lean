module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazim I. Mahmudov, "Explicit solution of
   second-order delayed discrete equations", arXiv:2502.19814, https://arxiv.org/abs/2502.19814.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2502_19814.ZTransformResolvent

/-!
# Explicit Solution of Second-Order Delayed Discrete Equations (`arXiv:2502.19814v1`)

This module formalizes Section 3 of Nazim I. Mahmudov, *Explicit solution of second-order delayed
discrete equations* (`arXiv:2502.19814v1`, `main.tex`):

1. **Closed-form solution representation**:
   `explicitDelayedSol` defines the explicit solution candidate on `ℤ`, together with its
   interval-indexed and causal-convolution forms (`explicitDelayedSol_nat_eq`).
2. **Theorem 1 (Eq. (3.1), lines 836–977)**: `explicitDelayedSol_eq_of_isExpBounded`
   (and `explicitDelayedSol_eq_of_isExpBounded_of_two_le` on `t ≥ 2`), proved via the unilateral
   `ℤ`-transform (`Analysis.eq_of_zTransform_eq_on_gt` and the resolvent identities from
   `ZTransformResolvent`) whenever `f` is exponentially bounded.
3. **Direct IVP verification & Theorem 2 (Eq. (3.6), lines 1126–1140)**:
   `isDelayedDiscreteSol_explicitDelayedSol` verifies directly via Lemma 8 (`fwdDiffSq_delayedCos`,
   `fwdDiffSq_delayedSin`) that `explicitDelayedSol` solves the IVP for arbitrary forcing `f`
   without exponential boundedness, yielding `explicitDelayedSol_eq` (and
   `explicitDelayedSol_eq_of_two_le` on `t ≥ 2`) by uniqueness.
4. **Source sign discrepancy counterexample**: `not_explicitDelayedSol_plus_paper` exhibits an
   explicit instance (`d = 1, m = 1, A = 0, B = 1, φ(-1) = 1, φ(0) = φ(1) = 0, f = 0, t = 2`)
   showing why the initial-history sum `\sum_{i=-m}^{-1} \mathrm{Sin}^{A,B}(t - i - m - 1) B`
   `\varphi(i)` carries a minus sign (matching line 950 of the proof) rather than the plus sign
   printed in Eq. (3.1) and Eq. (3.6).

## Main declarations

- `Papers.arxiv_2502_19814.explicitDelayedSol`,
  `Papers.arxiv_2502_19814.explicitDelayedSol_def`,
  `Papers.arxiv_2502_19814.explicitDelayedSol_nat_eq`.
- `Papers.arxiv_2502_19814.explicitDelayedSol_eq_of_isExpBounded`,
  `Papers.arxiv_2502_19814.explicitDelayedSol_eq_of_isExpBounded_of_two_le`.
- `Papers.arxiv_2502_19814.isDelayedDiscreteSol_explicitDelayedSol`,
  `Papers.arxiv_2502_19814.explicitDelayedSol_eq`,
  `Papers.arxiv_2502_19814.explicitDelayedSol_eq_of_two_le`,
  `Papers.arxiv_2502_19814.not_explicitDelayedSol_plus_paper`.

## Source correspondence

Anchored to compiled `main.tex`:
- Section 3 Theorem 1 (Eq. (3.1), lines 836–977): `explicitDelayedSol`,
  `explicitDelayedSol_eq_of_isExpBounded`, `explicitDelayedSol_eq_of_isExpBounded_of_two_le`.
- Section 3 Theorem 2 (Eq. (3.6), lines 1126–1140): `isDelayedDiscreteSol_explicitDelayedSol`,
  `explicitDelayedSol_eq`, `explicitDelayedSol_eq_of_two_le`.

## Formalization Notes

- Section 3, Theorem 1 (Eq. (3.1), line 849) & Theorem 2 (Eq. (3.6), line 1131): the
  initial-history sum `\sum_{i=-m}^{-1} \mathrm{Sin}^{A,B}(t - i - m - 1) B \varphi(i)` is
  printed with a leading `+` sign instead of the `-` sign derived on line 950 of the proof (see
  `explicitDelayedSol` and `not_explicitDelayedSol_plus_paper`).
-/

public section

namespace Papers.arxiv_2502_19814

open scoped BigOperators Matrix.Norms.L2Operator

open Finset

section ExplicitFormula

variable {d : ℕ}

/-- Closed-form explicit solution candidate for the second-order
delayed discrete IVP `\Delta^2 y(t) + A y(t) + B y(t - m) = f(t)` with initial history `φ` on
`[-m, 1]`, extended by `φ t` on `[-m, 1]` and `0` below `-m`:
`y(t) = \mathrm{Cos}^{A,B}(t)\varphi(0) + \mathrm{Sin}^{A,B}(t)\Delta\varphi(0) -
  \sum_{i=-m}^{-1} \mathrm{Sin}^{A,B}(t - i - m - 1) B \varphi(i) +
  \sum_{j=0}^{t-2} \mathrm{Sin}^{A,B}(t - j - 1) f(j)` for `t ≥ 0`. -/
@[expose]
noncomputable def explicitDelayedSol (A B : Matrix (Fin d) (Fin d) ℝ) (m : ℕ)
    (φ : ℤ → EuclideanSpace ℝ (Fin d)) (f : ℕ → EuclideanSpace ℝ (Fin d))
    (t : ℤ) : EuclideanSpace ℝ (Fin d) :=
  if 0 ≤ t then
    let n : ℕ := t.toNat
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedCos A B m (n : ℤ))) (φ 0) +
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedSin A B m (n : ℤ))) (fwdDiff φ 0) -
      ∑ k ∈ Finset.range m,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m)) +
      ∑ j ∈ Finset.range (n - 1),
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m ((n : ℤ) - (j : ℤ) - 1))) (f j)
  else if -(m : ℤ) ≤ t then φ t
  else 0

/-- Definitional unfolding of `explicitDelayedSol`. -/
theorem explicitDelayedSol_def (A B : Matrix (Fin d) (Fin d) ℝ) (m : ℕ)
    (φ : ℤ → EuclideanSpace ℝ (Fin d)) (f : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℤ) :
    explicitDelayedSol A B m φ f t =
      if 0 ≤ t then
        let n : ℕ := t.toNat
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedCos A B m (n : ℤ))) (φ 0) +
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedSin A B m (n : ℤ))) (fwdDiff φ 0) -
          ∑ k ∈ Finset.range m,
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m)) +
          ∑ j ∈ Finset.range (n - 1),
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (delayedSin A B m ((n : ℤ) - (j : ℤ) - 1))) (f j)
      else if -(m : ℤ) ≤ t then φ t
      else 0 :=
  rfl

/-- Evaluation of `explicitDelayedSol` at `n : ℕ` written with the integer interval `[-m, -1]`
and causal discrete convolution. -/
theorem explicitDelayedSol_nat_eq (A B : Matrix (Fin d) (Fin d) ℝ) (m : ℕ)
    (φ : ℤ → EuclideanSpace ℝ (Fin d)) (f : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    explicitDelayedSol A B m φ f (n : ℤ) =
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedCos A B m (n : ℤ))) (φ 0) +
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedSin A B m (n : ℤ))) (fwdDiff φ 0) -
        ∑ i ∈ Finset.Ico (-(m : ℤ)) 0,
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
            (delayedSin A B m ((n : ℤ) - i - m - 1) * B)) (φ i) +
        Analysis.causalConv
          (fun M v ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M) v)
          (fun s : ℕ ↦ delayedSin A B m ((s : ℤ) - 1)) f n := by
  have hnn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  simp only [explicitDelayedSol_def, hnn, ↓reduceIte, Int.toNat_natCast]
  have hhist : (∑ k ∈ Finset.range m,
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))) =
      ∑ i ∈ Finset.Ico (-(m : ℤ)) 0,
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m ((n : ℤ) - i - m - 1) * B)) (φ i) := by
    refine Finset.sum_bij (fun k _ ↦ (k : ℤ) - m) ?_ ?_ ?_ ?_
    · intro k hk
      have hkm := Finset.mem_range.mp hk
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro a _ b _ hab
      omega
    · intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨hi1, hi2⟩
      refine ⟨(i + m).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      have harg : (n : ℤ) - ((k : ℤ) - m) - m - 1 = (n : ℤ) - (k : ℤ) - 1 := by ring
      rw [harg]
  have hconv : (∑ j ∈ Finset.range (n - 1),
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (delayedSin A B m ((n : ℤ) - (j : ℤ) - 1))) (f j)) =
      Analysis.causalConv
        (fun M v ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M) v)
        (fun s : ℕ ↦ delayedSin A B m ((s : ℤ) - 1)) f n := by
    have hact_eq : (fun M v ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M) v) =
        fun M v ↦ matActionCLM (d := d) M v :=
      funext fun M ↦ funext fun v ↦ (matActionCLM_apply M v).symm
    rw [hact_eq, Analysis.causalConv_def]
    have hrew : (∑ j ∈ Finset.range (n - 1),
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m ((n : ℤ) - (j : ℤ) - 1))) (f j)) =
        ∑ j ∈ Finset.range (n - 1),
          matActionCLM (delayedSin A B m (((n - j : ℕ) : ℤ) - 1)) (f j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
      have harg : (n : ℤ) - (j : ℤ) - 1 = (((n - j : ℕ) : ℤ) - 1) := by omega
      rw [harg, matActionCLM_apply]
    have hbij : (∑ j ∈ Finset.range (n - 1),
        matActionCLM (delayedSin A B m (((n - j : ℕ) : ℤ) - 1)) (f j)) =
        ∑ s ∈ Finset.Ico 2 (n + 1),
          matActionCLM (delayedSin A B m ((s : ℤ) - 1)) (f (n - s)) := by
      refine Finset.sum_bij (s := Finset.range (n - 1)) (t := Finset.Ico 2 (n + 1))
        (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
      · intro j hj
        have hjn := Finset.mem_range.mp hj
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro a ha b hb hab
        have ha' := Finset.mem_range.mp ha
        have hb' := Finset.mem_range.mp hb
        omega
      · intro s hs
        rcases Finset.mem_Ico.mp hs with ⟨hs1, hs2⟩
        exact ⟨n - s, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
        rw [Nat.sub_sub_self hjn]
    rw [hrew, hbij]
    refine Finset.sum_subset (s₁ := Finset.Ico 2 (n + 1)) (s₂ := Finset.range (n + 1))
      (f := fun s ↦ matActionCLM (delayedSin A B m ((s : ℤ) - 1)) (f (n - s)))
      (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2) fun s hs hknot ↦ ?_
    have hsn : s < n + 1 := Finset.mem_range.mp hs
    have hs_le : s ≤ 1 := by
      by_contra hgt
      exact hknot (Finset.mem_Ico.mpr ⟨by omega, hsn⟩)
    have hle : ((s : ℤ) - 1) ≤ 0 := by omega
    rw [delayedSin_of_nonpos A B m hle, map_zero, zero_apply]
  rw [hhist, hconv]

end ExplicitFormula

section ZTransformProof

variable {d : ℕ}

private lemma toEuclideanCLM_mul_apply (M N : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (M * N)) v =
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M)
        ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) N) v) := by
  rw [map_mul, mul_apply_eq_comp]

private lemma toEuclideanCLM_one_apply (v : EuclideanSpace ℝ (Fin d)) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 : Matrix (Fin d) (Fin d) ℝ)) v = v := by
  rw [map_one, one_apply_eq_self]

private lemma zTransform_left_mul_eq {A B : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    {φ : ℤ → EuclideanSpace ℝ (Fin d)} {f : ℕ → EuclideanSpace ℝ (Fin d)}
    {y : ℤ → EuclideanSpace ℝ (Fin d)} (hy : IsDelayedDiscreteSol A B m φ f y)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hy_bound : ∀ t : ℕ, ‖y t‖ ≤ b₁ * b₂ ^ t)
    {z : ℝ} (hz_1 : 1 < z) (hz_y : b₂ < z) (hz_pos : 0 < z) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (characteristicPoly A B m z))
        (Analysis.zTransform (fun t : ℕ ↦ y t) z) =
      (z * (z - 1)) • φ 0 + z • fwdDiff φ 0 -
        (z ^ m)⁻¹ • ∑ k ∈ Finset.Icc 1 m,
          z ^ k • ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (φ (-(k : ℤ)))) +
        Analysis.zTransform f z := by
  have hy0 : y 0 = φ 0 := hy.2 0 (by omega) (by omega)
  have hy1 : y 1 = φ 1 := hy.2 1 (by omega) (by omega)
  have hz_norm_y : b₂ < ‖z‖ := by rw [Real.norm_of_nonneg hz_pos.le]; exact hz_y
  have hy1_bound : ∀ t : ℕ, ‖y ((t + 1 : ℕ) : ℤ)‖ ≤ (b₁ * b₂ ^ 1) * b₂ ^ t := fun t ↦ by
    calc
      ‖y ((t + 1 : ℕ) : ℤ)‖ ≤ b₁ * b₂ ^ (t + 1) := hy_bound (t + 1)
      _ = (b₁ * b₂ ^ 1) * b₂ ^ t := by rw [pow_add]; ring
  have hy2_bound : ∀ t : ℕ, ‖y ((t + 2 : ℕ) : ℤ)‖ ≤ (b₁ * b₂ ^ 2) * b₂ ^ t := fun t ↦ by
    calc
      ‖y ((t + 2 : ℕ) : ℤ)‖ ≤ b₁ * b₂ ^ (t + 2) := hy_bound (t + 2)
      _ = (b₁ * b₂ ^ 2) * b₂ ^ t := by rw [pow_add]; ring
  have hdiff_bound : ∀ t : ℕ, ‖fwdDiffSq y t‖ ≤ (b₁ * b₂ ^ 2 + 2 * (b₁ * b₂) + b₁) * b₂ ^ t := by
    intro t
    rw [fwdDiffSq_eq_sub_two_smul_add]
    have hc2 : (t : ℤ) + 2 = ((t + 2 : ℕ) : ℤ) := by omega
    have hc1 : (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) := by omega
    rw [hc2, hc1]
    calc
      ‖y ((t + 2 : ℕ) : ℤ) - (2 : ℕ) • y ((t + 1 : ℕ) : ℤ) + y t‖
          ≤ ‖y ((t + 2 : ℕ) : ℤ) - (2 : ℕ) • y ((t + 1 : ℕ) : ℤ)‖ + ‖y t‖ := norm_add_le _ _
      _ ≤ ‖y ((t + 2 : ℕ) : ℤ)‖ + ‖(2 : ℕ) • y ((t + 1 : ℕ) : ℤ)‖ + ‖y t‖ := by
          gcongr; exact norm_sub_le _ _
      _ = ‖y ((t + 2 : ℕ) : ℤ)‖ + 2 * ‖y ((t + 1 : ℕ) : ℤ)‖ + ‖y t‖ := by
          rw [← Nat.cast_smul_eq_nsmul ℝ 2, norm_smul, Real.norm_natCast]; norm_num
      _ ≤ b₁ * b₂ ^ (t + 2) + 2 * (b₁ * b₂ ^ (t + 1)) + b₁ * b₂ ^ t := by
          gcongr
          · exact hy_bound (t + 2)
          · exact hy_bound (t + 1)
          · exact hy_bound t
      _ = (b₁ * b₂ ^ 2 + 2 * (b₁ * b₂) + b₁) * b₂ ^ t := by rw [pow_add, pow_add]; ring
  have hAy_bound : ∀ t : ℕ, ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y t)‖ ≤
      (‖A‖ * b₁) * b₂ ^ t := fun t ↦ by
    rw [← matActionCLM_apply]
    calc
      ‖matActionCLM A (y t)‖ ≤ ‖A‖ * ‖y t‖ := norm_matActionCLM_le A (y t)
      _ ≤ ‖A‖ * (b₁ * b₂ ^ t) := mul_le_mul_of_nonneg_left (hy_bound t) (norm_nonneg A)
      _ = (‖A‖ * b₁) * b₂ ^ t := by ring
  have hBy_bound : ∀ t : ℕ,
      ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((t : ℤ) - m))‖ ≤
        (‖B‖ * (b₁ + ∑ k ∈ Finset.range m, ‖φ ((k : ℤ) - m)‖)) * (max b₂ 1) ^ t := by
    intro t
    rw [← matActionCLM_apply]
    have hb2m_ge1 : 1 ≤ max b₂ 1 := le_max_right b₂ 1
    have hydel : ‖y ((t : ℤ) - m)‖ ≤
        (b₁ + ∑ k ∈ Finset.range m, ‖φ ((k : ℤ) - m)‖) * (max b₂ 1) ^ t := by
      by_cases hmt : m ≤ t
      · have heq : (t : ℤ) - m = ((t - m : ℕ) : ℤ) := by omega
        calc
          ‖y ((t : ℤ) - m)‖ = ‖y ((t - m : ℕ) : ℤ)‖ := by rw [heq]
          _ ≤ b₁ * b₂ ^ (t - m) := hy_bound (t - m)
          _ ≤ b₁ * (max b₂ 1) ^ (t - m) := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hb₂ (le_max_left b₂ 1) (t - m)) hb₁
          _ ≤ b₁ * (max b₂ 1) ^ t := mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hb2m_ge1 (Nat.sub_le t m)) hb₁
          _ ≤ (b₁ + ∑ k ∈ Finset.range m, ‖φ ((k : ℤ) - m)‖) * (max b₂ 1) ^ t := by
              have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m, ‖φ ((k : ℤ) - m)‖ :=
                Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
              gcongr
              linarith
      · have htm : t < m := not_le.mp hmt
        have heq : y ((t : ℤ) - m) = φ ((t : ℤ) - m) := hy.2 _ (by omega) (by omega)
        have hmem : t ∈ Finset.range m := Finset.mem_range.mpr htm
        have hle_sum : ‖φ ((t : ℤ) - m)‖ ≤ ∑ k ∈ Finset.range m, ‖φ ((k : ℤ) - m)‖ :=
          Finset.single_le_sum (s := Finset.range m) (f := fun k : ℕ ↦ ‖φ ((k : ℤ) - m)‖)
            (fun _ _ ↦ norm_nonneg _) hmem
        rw [heq]
        calc
          ‖φ ((t : ℤ) - m)‖ ≤ b₁ + ∑ k ∈ Finset.range m, ‖φ ((k : ℤ) - m)‖ := by linarith
          _ = (b₁ + ∑ k ∈ Finset.range m, ‖φ ((k : ℤ) - m)‖) * 1 := (mul_one _).symm
          _ ≤ (b₁ + ∑ k ∈ Finset.range m, ‖φ ((k : ℤ) - m)‖) * (max b₂ 1) ^ t :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ hb2m_ge1)
                (add_nonneg hb₁ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    calc
      ‖matActionCLM B (y ((t : ℤ) - m))‖ ≤ ‖B‖ * ‖y ((t : ℤ) - m)‖ := norm_matActionCLM_le B _
      _ ≤ ‖B‖ * ((b₁ + ∑ k ∈ Finset.range m, ‖φ ((k : ℤ) - m)‖) * (max b₂ 1) ^ t) :=
          mul_le_mul_of_nonneg_left hydel (norm_nonneg B)
      _ = (‖B‖ * (b₁ + ∑ k ∈ Finset.range m, ‖φ ((k : ℤ) - m)‖)) * (max b₂ 1) ^ t := by ring
  have hzt_diff : Analysis.zTransform (fun t : ℕ ↦ fwdDiffSq y t) z =
      ((z - 1) ^ 2) • Analysis.zTransform (fun t : ℕ ↦ y t) z -
        (z * (z - 1)) • φ 0 - z • fwdDiff φ 0 := by
    have hfun : (fun t : ℕ ↦ fwdDiffSq y t) =
        fun t : ℕ ↦ (y ((t + 2 : ℕ) : ℤ) - (2 : ℝ) • y ((t + 1 : ℕ) : ℤ)) + y t := by
      funext t
      rw [fwdDiffSq_eq_sub_two_smul_add]
      have hc2 : (t : ℤ) + 2 = ((t + 2 : ℕ) : ℤ) := by omega
      have hc1 : (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) := by omega
      rw [hc2, hc1]
      norm_num [two_smul]
    have h12_bound : ∀ t : ℕ, ‖y ((t + 2 : ℕ) : ℤ) - (2 : ℝ) • y ((t + 1 : ℕ) : ℤ)‖ ≤
        (b₁ * b₂ ^ 2 + 2 * (b₁ * b₂)) * b₂ ^ t := fun t ↦ by
      calc
        ‖y ((t + 2 : ℕ) : ℤ) - (2 : ℝ) • y ((t + 1 : ℕ) : ℤ)‖
            ≤ ‖y ((t + 2 : ℕ) : ℤ)‖ + ‖(2 : ℝ) • y ((t + 1 : ℕ) : ℤ)‖ := norm_sub_le _ _
        _ = ‖y ((t + 2 : ℕ) : ℤ)‖ + 2 * ‖y ((t + 1 : ℕ) : ℤ)‖ := by
            rw [norm_smul, Real.norm_ofNat]
        _ ≤ b₁ * b₂ ^ (t + 2) + 2 * (b₁ * b₂ ^ (t + 1)) := by
            gcongr
            · exact hy_bound _
            · exact hy_bound _
        _ = (b₁ * b₂ ^ 2 + 2 * (b₁ * b₂)) * b₂ ^ t := by rw [pow_add, pow_add]; ring
    have hlin12 : Analysis.zTransform
        (fun t : ℕ ↦ y ((t + 2 : ℕ) : ℤ) - (2 : ℝ) • y ((t + 1 : ℕ) : ℤ)) z =
        Analysis.zTransform (fun t : ℕ ↦ y ((t + 2 : ℕ) : ℤ)) z -
          (2 : ℝ) • Analysis.zTransform (fun t : ℕ ↦ y ((t + 1 : ℕ) : ℤ)) z := by
      have hlin := Analysis.zTransform_linear (1 : ℝ) (-2 : ℝ)
        (by positivity) hb₂ hy2_bound (by positivity) hb₂ hy1_bound hz_norm_y hz_norm_y
      have hf12 : (fun t : ℕ ↦ (1 : ℝ) • y ((t + 2 : ℕ) : ℤ) + (-2 : ℝ) • y ((t + 1 : ℕ) : ℤ)) =
          fun t : ℕ ↦ y ((t + 2 : ℕ) : ℤ) - (2 : ℝ) • y ((t + 1 : ℕ) : ℤ) := by
        funext t; simp [sub_eq_add_neg]
      rw [← hf12, hlin]
      simp only [one_smul, neg_smul, sub_eq_add_neg]
    rw [hfun, Analysis.zTransform_add (by positivity) hb₂ h12_bound hb₁ hb₂ hy_bound
      hz_norm_y hz_norm_y, hlin12,
      Analysis.zTransform_shift hb₁ hb₂ hy_bound 2 hz_norm_y,
      Analysis.zTransform_shift hb₁ hb₂ hy_bound 1 hz_norm_y]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, tsub_zero, pow_one, hy0, hy1, fwdDiff_def]
    have hzsq : z ^ 2 = z * z := sq z
    have hz1 : z ^ (1 : ℕ) = z := pow_one z
    have hzm1sq : (z - 1) ^ 2 = z * z - z - z + 1 := by ring
    have hzzm1 : z * (z - 1) = z * z - z := by ring
    have h2z : (2 : ℝ) * z = z + z := two_mul z
    rw [hzsq, hz1, hzm1sq, hzzm1]
    simp only [smul_sub, sub_smul, add_smul, one_smul, smul_smul, h2z]
    abel
  have hzt_A : Analysis.zTransform
      (fun t : ℕ ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y t)) z =
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A)
        (Analysis.zTransform (fun t : ℕ ↦ y t) z) :=
    Analysis.zTransform_continuousLinearMap _ hb₁ hb₂ hy_bound hz_norm_y
  have hzt_B : Analysis.zTransform
      (fun t : ℕ ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((t : ℤ) - m))) z =
      (z ^ m)⁻¹ • ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
          (Analysis.zTransform (fun t : ℕ ↦ y t) z) +
        ∑ k ∈ Finset.Icc 1 m,
          z ^ k • ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (φ (-(k : ℤ))))) := by
    have hcomm : (fun t : ℕ ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((t : ℤ) - m))) =
        fun t : ℕ ↦ ((fun s : ℤ ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y s))
          ((t : ℤ) - m)) := rfl
    have hAy_bound_aux : ∀ t : ℕ, ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y t)‖ ≤
        (‖B‖ * b₁) * b₂ ^ t := fun t ↦ by
      rw [← matActionCLM_apply]
      calc
        ‖matActionCLM B (y t)‖ ≤ ‖B‖ * ‖y t‖ := norm_matActionCLM_le B (y t)
        _ ≤ ‖B‖ * (b₁ * b₂ ^ t) := mul_le_mul_of_nonneg_left (hy_bound t) (norm_nonneg B)
        _ = (‖B‖ * b₁) * b₂ ^ t := by ring
    have hzt_A_aux : Analysis.zTransform
        (fun t : ℕ ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y t)) z =
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
          (Analysis.zTransform (fun t : ℕ ↦ y t) z) :=
      Analysis.zTransform_continuousLinearMap _ hb₁ hb₂ hy_bound hz_norm_y
    rw [hcomm, Analysis.zTransform_int_sub
      (fun s : ℤ ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y s))
      (by positivity) hb₂ hAy_bound_aux m hz_norm_y, hzt_A_aux]
    congr 2
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
    rw [hy.2 (-(k : ℤ)) (by omega) (by omega)]
  have h12_eq : Analysis.zTransform
      (fun t : ℕ ↦ fwdDiffSq y t +
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y t)) z =
      Analysis.zTransform (fun t : ℕ ↦ fwdDiffSq y t) z +
        Analysis.zTransform
          (fun t : ℕ ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y t)) z :=
    Analysis.zTransform_add (by positivity) hb₂ hdiff_bound (by positivity) hb₂ hAy_bound
      hz_norm_y hz_norm_y
  have h12_bound : ∀ t : ℕ,
      ‖fwdDiffSq y t + (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y t)‖ ≤
        ((b₁ * b₂ ^ 2 + 2 * (b₁ * b₂) + b₁) + ‖A‖ * b₁) * b₂ ^ t := fun t ↦ by
    calc
      ‖fwdDiffSq y t + (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y t)‖
          ≤ ‖fwdDiffSq y t‖ + ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y t)‖ :=
            norm_add_le _ _
      _ ≤ (b₁ * b₂ ^ 2 + 2 * (b₁ * b₂) + b₁) * b₂ ^ t + (‖A‖ * b₁) * b₂ ^ t :=
            add_le_add (hdiff_bound t) (hAy_bound t)
      _ = ((b₁ * b₂ ^ 2 + 2 * (b₁ * b₂) + b₁) + ‖A‖ * b₁) * b₂ ^ t := by ring
  have h123_eq : Analysis.zTransform f z =
      Analysis.zTransform
        (fun t : ℕ ↦ fwdDiffSq y t +
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y t)) z +
      Analysis.zTransform
        (fun t : ℕ ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((t : ℤ) - m))) z := by
    have hfun : f = fun t : ℕ ↦
        (fwdDiffSq y t + (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y t)) +
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((t : ℤ) - m)) :=
      funext fun t ↦ (hy.1 t).symm
    have hz_norm_max : max b₂ 1 < ‖z‖ := by
      rw [Real.norm_of_nonneg hz_pos.le]
      exact max_lt hz_y hz_1
    have hB_C : 0 ≤ ‖B‖ * (b₁ + ∑ k ∈ Finset.range m, ‖φ ((k : ℤ) - m)‖) :=
      mul_nonneg (norm_nonneg _) (add_nonneg hb₁ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    rw [hfun]
    exact Analysis.zTransform_add (by positivity) hb₂ h12_bound hB_C (by positivity)
      hBy_bound hz_norm_y hz_norm_max
  rw [h123_eq, h12_eq, hzt_diff, hzt_A, hzt_B, characteristicPoly_def,
    map_add, map_add, map_smul, map_smul, add_apply,
    add_apply, smul_apply,
    smul_apply, toEuclideanCLM_one_apply, smul_add]
  abel

private lemma norm_mat_delayedCos_mul_le [NeZero d] (A B : Matrix (Fin d) (Fin d) ℝ) (m n : ℕ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedCos A B m (n : ℤ))) v‖ ≤
      ‖v‖ * (4 * (1 + ‖A‖ + ‖B‖)) ^ n := by
  rw [← matActionCLM_apply]
  calc
    ‖matActionCLM (delayedCos A B m n) v‖ ≤ ‖delayedCos A B m n‖ * ‖v‖ := norm_matActionCLM_le _ _
    _ ≤ (4 * (1 + ‖A‖ + ‖B‖)) ^ n * ‖v‖ := mul_le_mul_of_nonneg_right
        ((norm_delayedCos_le A B m n).trans (delayedCosBound_le_pow A B m n)) (norm_nonneg _)
    _ = ‖v‖ * (4 * (1 + ‖A‖ + ‖B‖)) ^ n := mul_comm _ _

private lemma norm_mat_delayedSin_mul_le [NeZero d] (A B : Matrix (Fin d) (Fin d) ℝ) (m n : ℕ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedSin A B m (n : ℤ))) v‖ ≤
      ‖v‖ * (4 * (1 + ‖A‖ + ‖B‖)) ^ n := by
  rw [← matActionCLM_apply]
  calc
    ‖matActionCLM (delayedSin A B m n) v‖ ≤ ‖delayedSin A B m n‖ * ‖v‖ := norm_matActionCLM_le _ _
    _ ≤ (4 * (1 + ‖A‖ + ‖B‖)) ^ n * ‖v‖ := mul_le_mul_of_nonneg_right
        ((norm_delayedSin_le A B m n).trans (delayedSinBound_le_pow A B m n)) (norm_nonneg _)
    _ = ‖v‖ * (4 * (1 + ‖A‖ + ‖B‖)) ^ n := mul_comm _ _

private lemma norm_delayedSin_sub_one_le [NeZero d] (A B : Matrix (Fin d) (Fin d) ℝ) (m s : ℕ) :
    ‖delayedSin A B m ((s : ℤ) - 1)‖ ≤ 1 * (4 * (1 + ‖A‖ + ‖B‖)) ^ s := by
  rcases s with _ | s
  · simp
  · have hsub : (((s + 1 : ℕ) : ℤ) - 1) = (s : ℤ) := by omega
    simp only [hsub, one_mul]
    exact (norm_delayedSin_le A B m s).trans
      ((delayedSinBound_le_pow A B m s).trans
        (pow_le_pow_right₀ (by have := norm_nonneg A; have := norm_nonneg B; linarith)
          (Nat.le_succ s)))

/-- **Theorem 1 (Eq. (3.1), lines 836–977)**: when `1 ≤ m` and `f` is exponentially bounded,
the solution `y` of the second-order delayed discrete IVP equals `explicitDelayedSol A B m φ f`
on `ℤ_{-m}^∞`, proved via the unilateral `\mathcal{Z}`-transform. -/
theorem explicitDelayedSol_eq_of_isExpBounded {A B : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hm : 1 ≤ m) {φ : ℤ → EuclideanSpace ℝ (Fin d)} {f : ℕ → EuclideanSpace ℝ (Fin d)}
    {y : ℤ → EuclideanSpace ℝ (Fin d)} (hy : IsDelayedDiscreteSol A B m φ f y)
    (hf : Analysis.IsExpBounded f) {t : ℤ} (ht : -(m : ℤ) ≤ t) :
    y t = explicitDelayedSol A B m φ f t := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim _ _
  have : NeZero d := ⟨hd.ne'⟩
  by_cases hneg : t < 0
  · have ht1 : t ≤ 1 := by omega
    rw [hy.2 t ht ht1, explicitDelayedSol_def]
    simp [not_le.mpr hneg, ht]
  · have hnn : 0 ≤ t := not_lt.mp hneg
    lift t to ℕ using hnn
    suffices hnat : (fun n : ℕ ↦ y n) = fun n : ℕ ↦ explicitDelayedSol A B m φ f n from
      congr_fun hnat t
    have hy_exp : Analysis.IsExpBounded (fun n : ℕ ↦ y n) := hy.isExpBounded hf
    let r₀ : ℝ := 4 * (1 + ‖A‖ + ‖B‖)
    have hr₀_pos : 0 < r₀ := by have := norm_nonneg A; have := norm_nonneg B; positivity
    have hcos_exp : Analysis.IsExpBounded
        (fun n : ℕ ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedCos A B m (n : ℤ))) (φ 0)) :=
      Analysis.IsExpBounded.of_norm_le_mul_pow
        (C := ‖φ 0‖) (norm_nonneg _) hr₀_pos.le
        (fun n ↦ norm_mat_delayedCos_mul_le A B m n (φ 0))
    have hsin_exp : Analysis.IsExpBounded
        (fun n : ℕ ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m (n : ℤ))) (fwdDiff φ 0)) :=
      Analysis.IsExpBounded.of_norm_le_mul_pow
        (C := ‖fwdDiff φ 0‖) (norm_nonneg _) hr₀_pos.le
        (fun n ↦ norm_mat_delayedSin_mul_le A B m n (fwdDiff φ 0))
    have hhist_exp : Analysis.IsExpBounded
        (fun n : ℕ ↦ ∑ k ∈ Finset.range m,
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
            (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))) := by
      have hterm_exp : ∀ k : ℕ, Analysis.IsExpBounded (fun n : ℕ ↦
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
            (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))) := by
        intro k
        refine (isExpBounded_delayedSin_sub_nat A B m k).of_norm_le_mul
          (C := ‖B‖ * ‖φ ((k : ℤ) - m)‖) (by positivity) fun n ↦ ?_
        rw [← matActionCLM_apply]
        calc
          ‖matActionCLM (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B) (φ ((k : ℤ) - m))‖
              ≤ ‖delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B‖ * ‖φ ((k : ℤ) - m)‖ :=
                norm_matActionCLM_le _ _
          _ ≤ (‖delayedSin A B m ((n : ℤ) - (k : ℤ) - 1)‖ * ‖B‖) * ‖φ ((k : ℤ) - m)‖ :=
                mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ = (‖B‖ * ‖φ ((k : ℤ) - m)‖) * ‖delayedSin A B m ((n : ℤ) - (k : ℤ) - 1)‖ := by ring
      suffices hrange : ∀ K : ℕ, Analysis.IsExpBounded
          (fun n : ℕ ↦ ∑ k ∈ Finset.range K,
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))) from hrange m
      intro K
      induction K with
      | zero => simpa using Analysis.IsExpBounded.const (0 : EuclideanSpace ℝ (Fin d))
      | succ k ih =>
        simpa [Finset.sum_range_succ] using ih.add (hterm_exp k)
    have hconv_exp : Analysis.IsExpBounded
        (Analysis.causalConv
          (fun M v ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M) v)
          (fun s : ℕ ↦ delayedSin A B m ((s : ℤ) - 1)) f) := by
      refine (isExpBounded_delayedSin_sub_one A B m).causalConv
        (fun M v ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M) v) zero_le_one
        (fun M v ↦ ?_) hf
      rw [one_mul, ← matActionCLM_apply]
      exact norm_matActionCLM_le M v
    have hsol_split : (fun n : ℕ ↦ explicitDelayedSol A B m φ f n) =
        fun n : ℕ ↦
          ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedCos A B m (n : ℤ))) (φ 0) +
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedSin A B m (n : ℤ)))
              (fwdDiff φ 0) -
            ∑ k ∈ Finset.range m,
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))) +
          Analysis.causalConv
            (fun M v ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M) v)
            (fun s : ℕ ↦ delayedSin A B m ((s : ℤ) - 1)) f n := by
      funext n
      rw [explicitDelayedSol_nat_eq]
      have hhist_eq : (∑ k ∈ Finset.range m,
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
            (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))) =
          ∑ i ∈ Finset.Ico (-(m : ℤ)) 0,
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (delayedSin A B m ((n : ℤ) - i - m - 1) * B)) (φ i) := by
        refine Finset.sum_bij (s := Finset.range m) (t := Finset.Ico (-(m : ℤ)) 0)
          (fun k _ ↦ (k : ℤ) - m) ?_ ?_ ?_ ?_
        · intro k hk
          have hkm := Finset.mem_range.mp hk
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro a _ b _ hab; omega
        · intro i hi
          rcases Finset.mem_Ico.mp hi with ⟨hi1, hi2⟩
          exact ⟨(i + m).toNat, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _
          have harg : (n : ℤ) - ((k : ℤ) - m) - m - 1 = (n : ℤ) - (k : ℤ) - 1 := by ring
          rw [harg]
      rw [hhist_eq]
    have hexp_sol : Analysis.IsExpBounded (fun n : ℕ ↦ explicitDelayedSol A B m φ f n) := by
      rw [hsol_split]
      exact ((hcos_exp.add hsin_exp).sub hhist_exp).add hconv_exp
    rcases hy_exp with ⟨b₁, hb₁, b₂, hb₂, hy_bound⟩
    rcases hf with ⟨c₁, hc₁, c₂, hc₂, hf_bound⟩
    let R : ℝ := max (max 2 r₀) (max b₂ c₂)
    refine Analysis.eq_of_zTransform_eq_on_gt ⟨b₁, hb₁, b₂, hb₂, hy_bound⟩ hexp_sol R fun z hz ↦ ?_
    have hz_r0 : r₀ < z := ((le_max_right 2 r₀).trans (le_max_left _ _)).trans_lt hz
    have hz_2 : 2 < z := ((le_max_left 2 r₀).trans (le_max_left _ _)).trans_lt hz
    have hz_1 : 1 < z := by linarith
    have hz_b2 : b₂ < z := ((le_max_left b₂ c₂).trans (le_max_right _ _)).trans_lt hz
    have hz_c2 : c₂ < z := ((le_max_right b₂ c₂).trans (le_max_right _ _)).trans_lt hz
    have hz_pos : 0 < z := by linarith
    have hz_max : max 2 r₀ < z := max_lt hz_2 hz_r0
    have hz_unit_bound : max 2 (2 + ‖A‖ + ‖B‖) < z := by
      refine lt_of_le_of_lt ?_ hz_max
      have := norm_nonneg A; have := norm_nonneg B
      exact max_le_max_left 2 (by linarith)
    have hunit : IsUnit (characteristicPoly A B m z) :=
      isUnit_characteristicPoly A B m hz_unit_bound
    rcases hunit with ⟨u, hu⟩
    have h1 := zTransform_left_mul_eq hy hb₁.le hb₂.le hy_bound hz_1 hz_b2 hz_pos
    have h2 : (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (characteristicPoly A B m z))
        (Analysis.zTransform (fun n : ℕ ↦ explicitDelayedSol A B m φ f n) z) =
        (z * (z - 1)) • φ 0 + z • fwdDiff φ 0 -
          (z ^ m)⁻¹ • ∑ k ∈ Finset.Icc 1 m,
            z ^ k • ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (φ (-(k : ℤ)))) +
          Analysis.zTransform f z := by
      have hcos_b : ∀ n : ℕ, ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedCos A B m (n : ℤ))) (φ 0)‖ ≤ ‖φ 0‖ * r₀ ^ n :=
        fun n ↦ norm_mat_delayedCos_mul_le A B m n (φ 0)
      have hsin_b : ∀ n : ℕ, ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedSin A B m (n : ℤ))) (fwdDiff φ 0)‖ ≤ ‖fwdDiff φ 0‖ * r₀ ^ n :=
        fun n ↦ norm_mat_delayedSin_mul_le A B m n (fwdDiff φ 0)
      have hconv_zt : Analysis.zTransform
          (Analysis.causalConv
            (fun M v ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M) v)
            (fun s : ℕ ↦ delayedSin A B m ((s : ℤ) - 1)) f) z =
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
            (Analysis.zTransform (fun s : ℕ ↦ delayedSin A B m ((s : ℤ) - 1)) z))
            (Analysis.zTransform f z) :=
        Analysis.zTransform_causalConv
          (matActionCLM (d := d)) zero_le_one hr₀_pos.le (norm_delayedSin_sub_one_le A B m)
          hc₁.le hc₂.le hf_bound
          (by simpa [Real.norm_of_nonneg hz_pos.le] using hz_r0)
          (by simpa [Real.norm_of_nonneg hz_pos.le] using hz_c2)
      have hcos_zt : (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (characteristicPoly A B m z))
          (Analysis.zTransform (fun n : ℕ ↦
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (delayedCos A B m (n : ℤ))) (φ 0)) z) =
          (z * (z - 1)) • φ 0 := by
        have heval : Analysis.zTransform (fun n : ℕ ↦
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (delayedCos A B m (n : ℤ))) (φ 0)) z =
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (Analysis.zTransform (fun n : ℕ ↦ delayedCos A B m (n : ℤ)) z)) (φ 0) :=
          Analysis.zTransform_continuousLinearMap
            ((matActionCLM (d := d)).flip (φ 0)) zero_le_one hr₀_pos.le
            (fun n ↦ by
              rw [one_mul]
              exact (norm_delayedCos_le A B m n).trans (delayedCosBound_le_pow A B m n))
            (by simpa [Real.norm_of_nonneg hz_pos.le] using hz_r0)
        rw [heval, ← toEuclideanCLM_mul_apply,
          characteristicPoly_mul_zTransform_delayedCos_nat A B hm hz_max,
          map_smul, smul_apply, toEuclideanCLM_one_apply]
      have hsin_zt : (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (characteristicPoly A B m z))
          (Analysis.zTransform (fun n : ℕ ↦
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (delayedSin A B m (n : ℤ))) (fwdDiff φ 0)) z) =
          z • fwdDiff φ 0 := by
        have heval : Analysis.zTransform (fun n : ℕ ↦
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (delayedSin A B m (n : ℤ))) (fwdDiff φ 0)) z =
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (Analysis.zTransform (fun n : ℕ ↦ delayedSin A B m (n : ℤ)) z)) (fwdDiff φ 0) :=
          Analysis.zTransform_continuousLinearMap
            ((matActionCLM (d := d)).flip (fwdDiff φ 0)) zero_le_one hr₀_pos.le
            (fun n ↦ by
              rw [one_mul]
              exact (norm_delayedSin_le A B m n).trans (delayedSinBound_le_pow A B m n))
            (by simpa [Real.norm_of_nonneg hz_pos.le] using hz_r0)
        rw [heval, ← toEuclideanCLM_mul_apply,
          characteristicPoly_mul_zTransform_delayedSin_nat A B hm hz_max,
          map_smul, smul_apply, toEuclideanCLM_one_apply]
      have hconv_zt_mul : (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (characteristicPoly A B m z))
          (Analysis.zTransform
            (Analysis.causalConv
              (fun M v ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M) v)
              (fun s : ℕ ↦ delayedSin A B m ((s : ℤ) - 1)) f) z) =
          Analysis.zTransform f z := by
        rw [hconv_zt, ← toEuclideanCLM_mul_apply,
          characteristicPoly_mul_zTransform_delayedSin_sub_one A B hm hz_max,
          toEuclideanCLM_one_apply]
      have hhist_term_b : ∀ k : ℕ, ∀ n : ℕ,
          ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
            (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))‖ ≤
            (‖B‖ * ‖φ ((k : ℤ) - m)‖) * r₀ ^ n := by
        intro k n
        rw [← matActionCLM_apply]
        have hs_le : ‖delayedSin A B m ((n : ℤ) - (k : ℤ) - 1)‖ ≤ r₀ ^ n := by
          by_cases hnk : k + 1 ≤ n
          · have hsub : (n : ℤ) - (k : ℤ) - 1 = ((n - (k + 1) : ℕ) : ℤ) := by omega
            rw [hsub]
            exact (norm_delayedSin_le A B m _).trans
              ((delayedSinBound_le_pow A B m _).trans
                (pow_le_pow_right₀ (by have := norm_nonneg A; have := norm_nonneg B; linarith)
                  (Nat.sub_le n (k + 1))))
          · rw [delayedSin_of_nonpos A B m (by omega), norm_zero]
            positivity
        calc
          ‖matActionCLM (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B) (φ ((k : ℤ) - m))‖
              ≤ ‖delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B‖ * ‖φ ((k : ℤ) - m)‖ :=
                norm_matActionCLM_le _ _
          _ ≤ (‖delayedSin A B m ((n : ℤ) - (k : ℤ) - 1)‖ * ‖B‖) * ‖φ ((k : ℤ) - m)‖ :=
                mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ (r₀ ^ n * ‖B‖) * ‖φ ((k : ℤ) - m)‖ := by gcongr
          _ = (‖B‖ * ‖φ ((k : ℤ) - m)‖) * r₀ ^ n := by ring
      have hhist_sum_b : ∀ s : Finset ℕ, ∀ n : ℕ,
          ‖∑ k ∈ s, (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
            (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))‖ ≤
            (∑ k ∈ s, ‖B‖ * ‖φ ((k : ℤ) - m)‖) * r₀ ^ n := by
        intro s n
        calc
          ‖∑ k ∈ s, (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))‖
              ≤ ∑ k ∈ s, ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                  (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))‖ :=
                norm_sum_le _ _
          _ ≤ ∑ k ∈ s, (‖B‖ * ‖φ ((k : ℤ) - m)‖) * r₀ ^ n :=
                Finset.sum_le_sum fun k _ ↦ hhist_term_b k n
          _ = (∑ k ∈ s, ‖B‖ * ‖φ ((k : ℤ) - m)‖) * r₀ ^ n := (Finset.sum_mul _ _ _).symm
      have hhist_zt : (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (characteristicPoly A B m z))
          (Analysis.zTransform (fun n : ℕ ↦
            ∑ k ∈ Finset.range m,
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))) z) =
          (z ^ m)⁻¹ • ∑ k ∈ Finset.Icc 1 m,
            z ^ k • ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (φ (-(k : ℤ)))) := by
        have hsum_zt : ∀ s : Finset ℕ,
            Analysis.zTransform (fun n : ℕ ↦
              ∑ k ∈ s, (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))) z =
            ∑ k ∈ s, Analysis.zTransform (fun n : ℕ ↦
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))) z := by
          intro s
          induction s using Finset.induction with
          | empty =>
            simp only [Finset.sum_empty]
            exact Analysis.zTransform_zero z
          | @insert a s' ha ih =>
            simp only [Finset.sum_insert ha]
            rw [Analysis.zTransform_add (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              hr₀_pos.le (hhist_term_b a)
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
              hr₀_pos.le (hhist_sum_b s')
              (by simpa [Real.norm_of_nonneg hz_pos.le] using hz_r0)
              (by simpa [Real.norm_of_nonneg hz_pos.le] using hz_r0), ih]
        rw [hsum_zt, map_sum, Finset.smul_sum]
        refine Finset.sum_bij (fun k _ ↦ m - k) ?_ ?_ ?_ ?_
        · intro k hk
          have hkm := Finset.mem_range.mp hk
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a ha b hb hab
          have ham := Finset.mem_range.mp ha
          have hbm := Finset.mem_range.mp hb
          omega
        · intro j hj
          rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
          exact ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk
          have hkm : k < m := Finset.mem_range.mp hk
          have hs_b : ∀ n : ℕ, ‖delayedSin A B m ((n : ℤ) - (k : ℤ) - 1)‖ ≤ 1 * r₀ ^ n := by
            intro n
            by_cases hnk : k + 1 ≤ n
            · have hsub : (n : ℤ) - (k : ℤ) - 1 = ((n - (k + 1) : ℕ) : ℤ) := by omega
              rw [hsub, one_mul]
              exact (norm_delayedSin_le A B m _).trans
                ((delayedSinBound_le_pow A B m _).trans
                  (pow_le_pow_right₀ (by have := norm_nonneg A; have := norm_nonneg B; linarith)
                    (Nat.sub_le n (k + 1))))
            · rw [delayedSin_of_nonpos A B m (by omega), norm_zero]
              positivity
          have heval : Analysis.zTransform (fun n : ℕ ↦
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))) z =
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (Analysis.zTransform (fun n : ℕ ↦ delayedSin A B m ((n : ℤ) - (k : ℤ) - 1)) z *
                  B)) (φ ((k : ℤ) - m)) := by
            have hlin : (fun n : ℕ ↦
                (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                  (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))) =
                fun n : ℕ ↦
                  (((matActionCLM (d := d)).flip (φ ((k : ℤ) - m))).comp
                    ((ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ)).flip B))
                    (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1)) := rfl
            rw [hlin, Analysis.zTransform_continuousLinearMap _ zero_le_one hr₀_pos.le hs_b
              (by simpa [Real.norm_of_nonneg hz_pos.le] using hz_r0)]
            rfl
          rw [heval, ← toEuclideanCLM_mul_apply, ← mul_assoc,
            characteristicPoly_mul_zTransform_delayedSin_sub_nat A B hm k hz_max,
            smul_mul_assoc, one_mul, map_smul, smul_apply, smul_smul]
          have hint : (k : ℤ) - (m : ℤ) = -((m - k : ℕ) : ℤ) := by omega
          rw [hint]
          congr 1
          have hadd : k + (m - k) = m := by omega
          calc
            (z ^ k)⁻¹ = (z ^ k)⁻¹ * (z ^ (m - k) * (z ^ (m - k))⁻¹) := by
              rw [mul_inv_cancel₀ (pow_ne_zero _ hz_pos.ne'), mul_one]
            _ = (z ^ k * z ^ (m - k))⁻¹ * z ^ (m - k) := by rw [mul_inv_rev]; ring
            _ = (z ^ m)⁻¹ * z ^ (m - k) := by rw [← pow_add, hadd]
      have h12_b : ∀ n : ℕ, ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedCos A B m (n : ℤ))) (φ 0) +
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
            (delayedSin A B m (n : ℤ))) (fwdDiff φ 0)‖ ≤
          (‖φ 0‖ + ‖fwdDiff φ 0‖) * r₀ ^ n := fun n ↦ by
        calc
          ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedCos A B m (n : ℤ))) (φ 0) +
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (delayedSin A B m (n : ℤ))) (fwdDiff φ 0)‖
              ≤ ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                  (delayedCos A B m (n : ℤ))) (φ 0)‖ +
                ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                  (delayedSin A B m (n : ℤ))) (fwdDiff φ 0)‖ := norm_add_le _ _
          _ ≤ ‖φ 0‖ * r₀ ^ n + ‖fwdDiff φ 0‖ * r₀ ^ n := add_le_add (hcos_b n) (hsin_b n)
          _ = (‖φ 0‖ + ‖fwdDiff φ 0‖) * r₀ ^ n := by ring
      have h123_b : ∀ n : ℕ, ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (delayedCos A B m (n : ℤ))) (φ 0) +
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
            (delayedSin A B m (n : ℤ))) (fwdDiff φ 0) -
          ∑ k ∈ Finset.range m,
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))‖ ≤
          ((‖φ 0‖ + ‖fwdDiff φ 0‖) +
            ∑ k ∈ Finset.range m, ‖B‖ * ‖φ ((k : ℤ) - m)‖) * r₀ ^ n := fun n ↦ by
        calc
          ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedCos A B m (n : ℤ))) (φ 0) +
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (delayedSin A B m (n : ℤ))) (fwdDiff φ 0) -
              ∑ k ∈ Finset.range m,
                (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                  (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))‖
              ≤ ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedCos A B m (n : ℤ))) (φ 0) +
                  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                    (delayedSin A B m (n : ℤ))) (fwdDiff φ 0)‖ +
                ‖∑ k ∈ Finset.range m,
                  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                    (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))‖ :=
                norm_sub_le _ _
          _ ≤ (‖φ 0‖ + ‖fwdDiff φ 0‖) * r₀ ^ n +
                (∑ k ∈ Finset.range m, ‖B‖ * ‖φ ((k : ℤ) - m)‖) * r₀ ^ n :=
                add_le_add (h12_b n) (hhist_sum_b _ n)
          _ = ((‖φ 0‖ + ‖fwdDiff φ 0‖) +
                ∑ k ∈ Finset.range m, ‖B‖ * ‖φ ((k : ℤ) - m)‖) * r₀ ^ n := by ring
      have hz_rc : max r₀ c₂ < z := max_lt hz_r0 hz_c2
      let ρ : ℝ := (max r₀ c₂ + z) / 2
      have hrc_pos : 0 < max r₀ c₂ := lt_of_lt_of_le hr₀_pos (le_max_left _ _)
      have hrc_lt_ρ : max r₀ c₂ < ρ := by simp only [ρ]; linarith
      have hρ_lt_z : ρ < z := by simp only [ρ]; linarith
      have hρ_pos : 0 < ρ := lt_trans hrc_pos hrc_lt_ρ
      let M : ℕ := Nat.ceil (max r₀ c₂ / (ρ - max r₀ c₂)) + 1
      have hM_bound : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (max r₀ c₂) ^ n ≤ (M : ℝ) * ρ ^ n := by
        intro n
        induction n with
        | zero =>
          simp only [zero_add, pow_zero, mul_one, M]
          exact_mod_cast (by omega : 1 ≤ Nat.ceil (max r₀ c₂ / (ρ - max r₀ c₂)) + 1)
        | succ k ih =>
          by_cases hkM : k + 1 < M
          · have h1 : ((k + 1 + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ M)
            have h2 : (max r₀ c₂) ^ (k + 1) ≤ ρ ^ (k + 1) :=
              pow_le_pow_left₀ hrc_pos.le hrc_lt_ρ.le (k + 1)
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
          · have hge : (M : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
              exact_mod_cast (Nat.not_lt.mp hkM)
            have hceil : max r₀ c₂ / (ρ - max r₀ c₂) ≤ (M : ℝ) :=
              (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ M))
            have hδ_pos : 0 < ρ - max r₀ c₂ := sub_pos.mpr hrc_lt_ρ
            have hstep1 : max r₀ c₂ ≤ ((k + 1 : ℕ) : ℝ) * (ρ - max r₀ c₂) := by
              have hmul : max r₀ c₂ ≤ (M : ℝ) * (ρ - max r₀ c₂) :=
                (div_le_iff₀ hδ_pos).mp hceil
              exact hmul.trans (mul_le_mul_of_nonneg_right hge hδ_pos.le)
            have hstep2 : ((k + 1 + 1 : ℕ) : ℝ) * max r₀ c₂ ≤ ((k + 1 : ℕ) : ℝ) * ρ := by
              have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by
                push_cast; ring
              rw [hcast]
              linarith
            calc
              ((k + 1 + 1 : ℕ) : ℝ) * (max r₀ c₂) ^ (k + 1)
                  = (((k + 1 + 1 : ℕ) : ℝ) * max r₀ c₂) * (max r₀ c₂) ^ k := by
                    rw [pow_succ']; ring
              _ ≤ (((k + 1 : ℕ) : ℝ) * ρ) * (max r₀ c₂) ^ k :=
                    mul_le_mul_of_nonneg_right hstep2 (by positivity)
              _ = (((k + 1 : ℕ) : ℝ) * (max r₀ c₂) ^ k) * ρ := by ring
              _ ≤ ((M : ℝ) * ρ ^ k) * ρ :=
                    mul_le_mul_of_nonneg_right ih hρ_pos.le
              _ = (M : ℝ) * ρ ^ (k + 1) := by rw [pow_succ']; ring
      have hconv_b' : ∀ n : ℕ, ‖Analysis.causalConv
          (fun M v ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M) v)
          (fun s : ℕ ↦ delayedSin A B m ((s : ℤ) - 1)) f n‖ ≤
          (c₁ * (M : ℝ)) * ρ ^ n := fun n ↦ by
        calc
          ‖Analysis.causalConv
              (fun M v ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M) v)
              (fun s : ℕ ↦ delayedSin A B m ((s : ℤ) - 1)) f n‖
              ≤ ∑ j ∈ Finset.range (n + 1),
                  ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                    (delayedSin A B m ((j : ℤ) - 1))) (f (n - j))‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range (n + 1), (1 * c₁) * (max r₀ c₂) ^ n := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                rw [← matActionCLM_apply]
                calc
                  ‖matActionCLM (delayedSin A B m ((j : ℤ) - 1)) (f (n - j))‖
                      ≤ ‖delayedSin A B m ((j : ℤ) - 1)‖ * ‖f (n - j)‖ :=
                        norm_matActionCLM_le _ _
                  _ ≤ (1 * r₀ ^ j) * (c₁ * c₂ ^ (n - j)) :=
                        mul_le_mul (norm_delayedSin_sub_one_le A B m j)
                          (hf_bound (n - j)) (norm_nonneg _) (by positivity)
                  _ = (1 * c₁) * (r₀ ^ j * c₂ ^ (n - j)) := by ring
                  _ ≤ (1 * c₁) * ((max r₀ c₂) ^ j * (max r₀ c₂) ^ (n - j)) := by
                        gcongr
                        · exact le_max_left _ _
                        · exact le_max_right _ _
                  _ = (1 * c₁) * (max r₀ c₂) ^ n := by
                        rw [← pow_add, Nat.add_sub_of_le hjn]
          _ = c₁ * (((n + 1 : ℕ) : ℝ) * (max r₀ c₂) ^ n) := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ c₁ * ((M : ℝ) * ρ ^ n) := mul_le_mul_of_nonneg_left (hM_bound n) hc₁.le
          _ = (c₁ * (M : ℝ)) * ρ ^ n := by ring
      have hC12 : 0 ≤ ‖φ 0‖ + ‖fwdDiff φ 0‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      have hC_hist : 0 ≤ ∑ k ∈ Finset.range m, ‖B‖ * ‖φ ((k : ℤ) - m)‖ :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hC123 : 0 ≤ (‖φ 0‖ + ‖fwdDiff φ 0‖) +
          ∑ k ∈ Finset.range m, ‖B‖ * ‖φ ((k : ℤ) - m)‖ := add_nonneg hC12 hC_hist
      have hCconv : 0 ≤ c₁ * (M : ℝ) := mul_nonneg hc₁.le (Nat.cast_nonneg _)
      have hz_norm_r0 : r₀ < ‖z‖ := by rw [Real.norm_of_nonneg hz_pos.le]; exact hz_r0
      have hz_norm_ρ : ρ < ‖z‖ := by rw [Real.norm_of_nonneg hz_pos.le]; exact hρ_lt_z
      have hlin_sub : Analysis.zTransform (fun n : ℕ ↦
          ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedCos A B m (n : ℤ))) (φ 0) +
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (delayedSin A B m (n : ℤ))) (fwdDiff φ 0)) -
          ∑ k ∈ Finset.range m,
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))) z =
          (Analysis.zTransform (fun n : ℕ ↦
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedCos A B m (n : ℤ))) (φ 0)) z +
            Analysis.zTransform (fun n : ℕ ↦
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (delayedSin A B m (n : ℤ))) (fwdDiff φ 0)) z) -
          Analysis.zTransform (fun n : ℕ ↦
            ∑ k ∈ Finset.range m,
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))) z := by
        have hsub_lin := Analysis.zTransform_linear (1 : ℝ) (-1 : ℝ)
          hC12 hr₀_pos.le h12_b hC_hist hr₀_pos.le (hhist_sum_b (Finset.range m))
          hz_norm_r0 hz_norm_r0
        have hadd_lin := Analysis.zTransform_add (norm_nonneg _) hr₀_pos.le hcos_b
          (norm_nonneg _) hr₀_pos.le hsin_b hz_norm_r0 hz_norm_r0
        have hf_sub : (fun n : ℕ ↦
            (1 : ℝ) • ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (delayedCos A B m (n : ℤ))) (φ 0) +
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (delayedSin A B m (n : ℤ))) (fwdDiff φ 0)) +
            (-1 : ℝ) • ∑ k ∈ Finset.range m,
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m))) =
            fun n : ℕ ↦
              ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (delayedCos A B m (n : ℤ))) (φ 0) +
                (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                  (delayedSin A B m (n : ℤ))) (fwdDiff φ 0)) -
              ∑ k ∈ Finset.range m,
                (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                  (delayedSin A B m ((n : ℤ) - (k : ℤ) - 1) * B)) (φ ((k : ℤ) - m)) := by
          funext n; simp [sub_eq_add_neg]
        rw [← hf_sub, hsub_lin, hadd_lin]
        simp only [one_smul, neg_smul, sub_eq_add_neg]
      rw [hsol_split, Analysis.zTransform_add hC123 hr₀_pos.le h123_b
        hCconv hρ_pos.le hconv_b' hz_norm_r0 hz_norm_ρ,
        hlin_sub, map_add, map_sub, map_add, hcos_zt, hsin_zt, hhist_zt, hconv_zt_mul]
    have hmul_eq : (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (characteristicPoly A B m z))
        (Analysis.zTransform (fun n : ℕ ↦ y n) z) =
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (characteristicPoly A B m z))
        (Analysis.zTransform (fun n : ℕ ↦ explicitDelayedSol A B m φ f n) z) :=
      h1.trans h2.symm
    have hinv := congrArg (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (↑u⁻¹)) hmul_eq
    rw [← toEuclideanCLM_mul_apply, ← toEuclideanCLM_mul_apply, ← hu, Units.inv_mul,
      toEuclideanCLM_one_apply, toEuclideanCLM_one_apply] at hinv
    exact hinv

/-- Specialization of Theorem 1 (Eq. (3.1), line 853) to `t ≥ 2`. -/
theorem explicitDelayedSol_eq_of_isExpBounded_of_two_le {A B : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hm : 1 ≤ m) {φ : ℤ → EuclideanSpace ℝ (Fin d)} {f : ℕ → EuclideanSpace ℝ (Fin d)}
    {y : ℤ → EuclideanSpace ℝ (Fin d)} (hy : IsDelayedDiscreteSol A B m φ f y)
    (hf : Analysis.IsExpBounded f) {t : ℤ} (ht : 2 ≤ t) :
    y t = explicitDelayedSol A B m φ f t :=
  explicitDelayedSol_eq_of_isExpBounded hm hy hf (by omega)

end ZTransformProof

end Papers.arxiv_2502_19814

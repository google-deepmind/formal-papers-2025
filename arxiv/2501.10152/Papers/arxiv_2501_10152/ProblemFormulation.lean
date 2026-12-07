module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, Joonwoo Bae, "Quantum Advantage in Locally Differentially Private Hypothesis Testing",
   arXiv:2501.10152 (v1), https://arxiv.org/abs/2501.10152. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10152.Divergences

/-!
# Problem Formulation: Hypotheses, Output Ensembles, Utilities, and PUTs

Smoothed point-mass and uniform hypotheses, quantum and classical output ensembles, symmetric and
asymmetric error-exponent utilities, and optimal quantum and classical privacy-utility trade-offs
(PUTs) together with boundedness and nonemptiness guarantees, corresponding to Section III of Nam,
Park, Lee, and Bae (`arXiv:2501.10152v4`).

## Main declarations

- `Papers.arxiv_2501_10152.smoothedPointMass`, `Papers.arxiv_2501_10152.uniformDist`:
  smoothed point-mass distributions `P^{h, η}` and uniform distribution `P^0`.
- `Papers.arxiv_2501_10152.ensembleState`, `Papers.arxiv_2501_10152.classicalOutput`:
  quantum state ensembles `ρ_P` and classical output distributions `qᵀ P`.
- `Papers.arxiv_2501_10152.quantumSymmUtility`,
  `Papers.arxiv_2501_10152.quantumAsymmUtility`,
  `Papers.arxiv_2501_10152.classicalSymmUtility`,
  `Papers.arxiv_2501_10152.classicalAsymmUtility`:
  single-letter symmetric and asymmetric error-exponent utilities.
- `Papers.arxiv_2501_10152.quantumSymmPUT`, `Papers.arxiv_2501_10152.quantumAsymmPUT`,
  `Papers.arxiv_2501_10152.classicalSymmPUT`, `Papers.arxiv_2501_10152.classicalAsymmPUT`,
  `Papers.arxiv_2501_10152.classicalSymmPUT_le_quantumSymmPUT`,
  `Papers.arxiv_2501_10152.classicalAsymmPUT_le_quantumAsymmPUT`: optimal quantum and classical
  privacy-utility trade-offs (PUTs), nonemptiness/boundedness APIs, and classical-to-quantum PUT
  dominance.

## Source correspondence

- `draft.tex`, Section `\label{sec:prob_formulation}`
  (`arXiv:2501.10152v4`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set
open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2501_10152

section ProblemFormulation

/-- Smoothed point-mass distribution `P^{h, η}_x = η δ_{h, x} + (1 - η) / v` on `Fin v`. -/
def smoothedPointMass (v : ℕ) (η : ℝ) (h : Fin v) : Fin v → ℝ :=
  fun x ↦ (if h = x then η else 0) + (1 - η) / v

/-- Definitional unfolding of `smoothedPointMass`. -/
theorem smoothedPointMass_def (v : ℕ) (η : ℝ) (h : Fin v) :
    smoothedPointMass v η h = fun x ↦ (if h = x then η else 0) + (1 - η) / v := rfl

/-- Pointwise evaluation of `smoothedPointMass`. -/
@[simp, grind =]
theorem smoothedPointMass_apply (v : ℕ) (η : ℝ) (h x : Fin v) :
    smoothedPointMass v η h x = (if h = x then η else 0) + (1 - η) / v := rfl

/-- For `v ≥ 1` and `η ∈ [0, 1]`, `smoothedPointMass v η h` is entrywise nonnegative. -/
theorem smoothedPointMass_nonneg {v : ℕ} (hv : 1 ≤ v) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (h x : Fin v) : 0 ≤ smoothedPointMass v η h x := by
  rw [smoothedPointMass_apply]
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have h1 : 0 ≤ if h = x then η else 0 := by split_ifs <;> linarith
  have h2 : 0 ≤ (1 - η) / v := div_nonneg (sub_nonneg.mpr hη1) hv_pos.le
  linarith

/-- For `v ≥ 1`, `smoothedPointMass v η h` sums to `1`. -/
theorem sum_smoothedPointMass {v : ℕ} (hv : 1 ≤ v) (η : ℝ) (h : Fin v) :
    ∑ x : Fin v, smoothedPointMass v η h x = 1 := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [smoothedPointMass_apply, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hv_ne]
  ring

/-- At `η = 1`, `smoothedPointMass v 1 h` is the point mass at `h`. -/
theorem smoothedPointMass_one (v : ℕ) (h x : Fin v) :
    smoothedPointMass v 1 h x = if h = x then 1 else 0 := by
  simp [smoothedPointMass_apply]

/-- Uniform distribution `P^0_x = 1 / v` on `Fin v`. -/
def uniformDist (v : ℕ) : Fin v → ℝ :=
  fun _ ↦ (1 : ℝ) / v

/-- Definitional unfolding of `uniformDist`. -/
theorem uniformDist_def (v : ℕ) : uniformDist v = fun _ ↦ (1 : ℝ) / v := rfl

/-- Pointwise evaluation of `uniformDist`. -/
@[simp, grind =]
theorem uniformDist_apply (v : ℕ) (x : Fin v) : uniformDist v x = (1 : ℝ) / v := rfl

/-- `uniformDist v` is entrywise nonnegative. -/
theorem uniformDist_nonneg (v : ℕ) (x : Fin v) : 0 ≤ uniformDist v x := by
  rw [uniformDist_apply]; positivity

/-- For `v ≥ 1`, `uniformDist v` sums to `1`. -/
theorem sum_uniformDist {v : ℕ} (hv : 1 ≤ v) : ∑ x : Fin v, uniformDist v x = 1 := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [uniformDist_apply, mul_inv_cancel₀ hv_ne]

/-- Every smoothed point mass is bounded entrywise by `v` times the uniform distribution. -/
theorem smoothedPointMass_le_card_mul_uniformDist {v : ℕ} (hv : 1 ≤ v) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (h x : Fin v) :
    smoothedPointMass v η h x ≤ v * uniformDist v x := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  rw [smoothedPointMass_apply, uniformDist_apply]
  split_ifs
  · have hnum : η * v + (1 - η) ≤ v := by nlinarith
    calc η + (1 - η) / v = (η * v + (1 - η)) / v := by field_simp [hv_pos.ne']
      _ ≤ v / v := div_le_div_of_nonneg_right hnum hv_pos.le
      _ = v * (1 / v) := by ring
  · have hnum : 1 - η ≤ v := by linarith
    calc 0 + (1 - η) / v = (1 - η) / v := zero_add _
      _ ≤ v / v := div_le_div_of_nonneg_right hnum hv_pos.le
      _ = v * (1 / v) := by ring

/-- Output quantum state ensemble `ρ_P = ∑_x P_x Q_x` induced by distribution `P` and channel
`Q`. -/
def ensembleState {v d : ℕ} (P : Fin v → ℝ) (Q : Fin v → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ x : Fin v, (P x : ℂ) • Q x

/-- Definitional unfolding of `ensembleState`. -/
theorem ensembleState_def {v d : ℕ} (P : Fin v → ℝ) (Q : Fin v → Matrix (Fin d) (Fin d) ℂ) :
    ensembleState P Q = ∑ x : Fin v, (P x : ℂ) • Q x := rfl

/-- `ensembleState P Q` is a density matrix whenever `P` is a probability vector and `Q` is a CQ
channel. -/
theorem isDensityMatrix_ensembleState {v d : ℕ} {P : Fin v → ℝ}
    {Q : Fin v → Matrix (Fin d) (Fin d) ℂ}
    (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) (hQ : IsCQChannel Q) :
    (ensembleState P Q).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · have hsum : ensembleState P Q = ∑ x : Fin v, P x • Q x := by
      rw [ensembleState_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ext i j; simp [Complex.real_smul]
    rw [hsum]
    refine Finset.sum_induction (fun x ↦ P x • Q x) Matrix.PosSemidef
      (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun x _ ↦ ?_
    exact Matrix.PosSemidef.smul (hQ x).posSemidef (hP0 x)
  · rw [ensembleState_def, Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, fun x ↦ (hQ x).trace, smul_eq_mul, mul_one, ← Complex.ofReal_sum,
      hP1, Complex.ofReal_one]

/-- Any two output ensemble states of an `ε`-QLDP mechanism satisfy `ρ_P ≤ e^ε ρ_R`. -/
theorem ensembleState_loewner_of_isQLDP {v d : ℕ} {ε : ℝ}
    {Q : Fin v → Matrix (Fin d) (Fin d) ℂ} (hQ : IsQLDP ε Q)
    {P R : Fin v → ℝ} (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (hR0 : ∀ x, 0 ≤ R x) (hR1 : ∑ x, R x = 1) :
    ((Real.exp ε : ℂ) • ensembleState R Q - ensembleState P Q).PosSemidef := by
  have hloew := (isQLDP_iff_loewner ε Q).mp hQ |>.2
  have hdecomp : (Real.exp ε : ℂ) • ensembleState R Q - ensembleState P Q =
      ∑ x : Fin v, ∑ x' : Fin v, (P x * R x') • ((Real.exp ε : ℂ) • Q x' - Q x) := by
    rw [ensembleState_def, ensembleState_def]
    have hL : (Real.exp ε : ℂ) • ∑ x' : Fin v, (R x' : ℂ) • Q x' =
        ∑ x : Fin v, ∑ x' : Fin v, (P x * R x') • ((Real.exp ε : ℂ) • Q x') := by
      conv_rhs => rw [Finset.sum_comm]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      have hfactor : ∑ x : Fin v, (P x * R x') • ((Real.exp ε : ℂ) • Q x') =
          (∑ x : Fin v, P x) • (R x' • ((Real.exp ε : ℂ) • Q x')) := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [mul_smul]
      rw [hfactor, hP1, one_smul]
      ext i j; simp [Complex.real_smul, mul_left_comm]
    have hR_eq : ∑ x : Fin v, (P x : ℂ) • Q x =
        ∑ x : Fin v, ∑ x' : Fin v, (P x * R x') • Q x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hfactor : ∑ x' : Fin v, (P x * R x') • Q x =
          (∑ x' : Fin v, R x') • (P x • Q x) := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        rw [mul_comm, mul_smul]
      rw [hfactor, hR1, one_smul]
      ext i j; simp [Complex.real_smul]
    rw [hL, hR_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [smul_sub]
  rw [hdecomp]
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ hA hB ↦ hA.add hB)
    Matrix.PosSemidef.zero fun x _ ↦ ?_
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ hA hB ↦ hA.add hB)
    Matrix.PosSemidef.zero fun x' _ ↦ ?_
  exact Matrix.PosSemidef.smul (hloew x x') (mul_nonneg (hP0 x) (hR0 x'))

/-- At `η = 1`, `ensembleState (smoothedPointMass v 1 h) Q = Q h`. -/
@[simp]
theorem ensembleState_smoothedPointMass_one {v d : ℕ} (h : Fin v)
    (Q : Fin v → Matrix (Fin d) (Fin d) ℂ) :
    ensembleState (smoothedPointMass v 1 h) Q = Q h := by
  rw [ensembleState_def, Finset.sum_eq_single h]
  · simp
  · intro x _ hx
    simp [hx.symm]
  · intro hmem; exact absurd (Finset.mem_univ h) hmem

/-- Decomposition `ρ_{h, η} = η Q_h + (1 - η) ρ_0`. -/
theorem ensembleState_smoothedPointMass {v d : ℕ} (η : ℝ) (h : Fin v)
    (Q : Fin v → Matrix (Fin d) (Fin d) ℂ) :
    ensembleState (smoothedPointMass v η h) Q =
      (η : ℂ) • Q h + ((1 - η : ℝ) : ℂ) • ensembleState (uniformDist v) Q := by
  rw [ensembleState_def, ensembleState_def, Finset.smul_sum]
  have hsplit : ∑ x : Fin v, (smoothedPointMass v η h x : ℂ) • Q x =
      (∑ x : Fin v, (if h = x then (η : ℂ) else 0) • Q x) +
        (∑ x : Fin v, (((1 - η) / v : ℝ) : ℂ) • Q x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smoothedPointMass_apply, Complex.ofReal_add, add_smul]
    congr 1
    split_ifs <;> simp
  rw [hsplit]
  congr 1
  · rw [Finset.sum_eq_single h]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro hmem; exact absurd (Finset.mem_univ h) hmem
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [uniformDist_apply, smul_smul, ← Complex.ofReal_mul]
    congr 2; ring

/-- Output classical distribution `(qᵀ P)_y = ∑_x P_x q_{x, y}` induced by `P` and `q`. -/
def classicalOutput {v b : ℕ} (P : Fin v → ℝ) (q : Matrix (Fin v) (Fin b) ℝ) : Fin b → ℝ :=
  fun y ↦ ∑ x : Fin v, P x * q x y

/-- Definitional unfolding of `classicalOutput`. -/
theorem classicalOutput_def {v b : ℕ} (P : Fin v → ℝ) (q : Matrix (Fin v) (Fin b) ℝ) :
    classicalOutput P q = fun y ↦ ∑ x : Fin v, P x * q x y := rfl

/-- Pointwise evaluation of `classicalOutput`. -/
@[simp, grind =]
theorem classicalOutput_apply {v b : ℕ} (P : Fin v → ℝ) (q : Matrix (Fin v) (Fin b) ℝ) (y : Fin b) :
    classicalOutput P q y = ∑ x : Fin v, P x * q x y := rfl

/-- `classicalOutput P q` is entrywise nonnegative when `P ≥ 0` and `q` is row stochastic. -/
theorem classicalOutput_nonneg {v b : ℕ} {P : Fin v → ℝ} {q : Matrix (Fin v) (Fin b) ℝ}
    (hP0 : ∀ x, 0 ≤ P x) (hq : IsRowStochastic q) (y : Fin b) :
    0 ≤ classicalOutput P q y :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hP0 x) (hq.1 x y)

/-- `classicalOutput P q` sums to `1` when `P` sums to `1` and `q` is row stochastic. -/
theorem sum_classicalOutput {v b : ℕ} {P : Fin v → ℝ} {q : Matrix (Fin v) (Fin b) ℝ}
    (hP1 : ∑ x, P x = 1) (hq : IsRowStochastic q) :
    ∑ y : Fin b, classicalOutput P q y = 1 := by
  simp_rw [classicalOutput_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hq.2, mul_one, hP1]

/-- Diagonal embedding commutes with `classicalOutput` and `ensembleState`. -/
theorem diagState_classicalOutput {v b : ℕ} (P : Fin v → ℝ) (q : Matrix (Fin v) (Fin b) ℝ) :
    diagState (classicalOutput P q) = ensembleState P (diagChannel q) := by
  ext i j
  simp only [diagState_def, diagChannel_apply, classicalOutput_apply, ensembleState_def,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul]
  split_ifs with h
  · rfl
  · simp

/-- Any two output distributions of an `ε`-LDP mechanism satisfy `(qᵀ P)_y ≤ e^ε (qᵀ R)_y`. -/
theorem classicalOutput_le_of_isLDP {v b : ℕ} {ε : ℝ} {q : Matrix (Fin v) (Fin b) ℝ}
    (hq : IsLDP ε q) {P R : Fin v → ℝ} (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (hR0 : ∀ x, 0 ≤ R x) (hR1 : ∑ x, R x = 1) (y : Fin b) :
    classicalOutput P q y ≤ Real.exp ε * classicalOutput R q y := by
  rw [classicalOutput_apply, classicalOutput_apply]
  calc ∑ x : Fin v, P x * q x y
      = ∑ x : Fin v, ∑ x' : Fin v, P x * R x' * q x y := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        calc P x * q x y = P x * (∑ x', R x') * q x y := by rw [hR1, mul_one]
          _ = ∑ x', P x * R x' * q x y := by rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ ∑ x : Fin v, ∑ x' : Fin v, P x * R x' * (Real.exp ε * q x' y) := by
        refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun x' _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hq.2 x x' y) (mul_nonneg (hP0 x) (hR0 x'))
    _ = Real.exp ε * ∑ x' : Fin v, R x' * q x' y := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        have hinner : ∑ x : Fin v, P x * R x' * (Real.exp ε * q x' y) =
            (∑ x : Fin v, P x) * (Real.exp ε * (R x' * q x' y)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hinner, hP1, one_mul]

/-- Any two output distributions of an `ε`-LDP mechanism share a strictly positive coordinate. -/
theorem exists_pos_classicalOutput_of_isLDP {v b : ℕ} {ε : ℝ}
    {q : Matrix (Fin v) (Fin b) ℝ} (hq : IsLDP ε q)
    {P R : Fin v → ℝ} (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (hR0 : ∀ x, 0 ≤ R x) (hR1 : ∑ x, R x = 1) :
    ∃ y : Fin b, 0 < classicalOutput P q y ∧ 0 < classicalOutput R q y := by
  have hsum : 0 < ∑ y : Fin b, classicalOutput P q y := by
    rw [sum_classicalOutput hP1 hq.1]; exact zero_lt_one
  have hex : ∃ y : Fin b, 0 < classicalOutput P q y := by
    by_contra hall
    push Not at hall
    have hle0 : ∑ y : Fin b, classicalOutput P q y ≤ 0 :=
      Finset.sum_nonpos fun y _ ↦ hall y
    linarith
  obtain ⟨y₀, hy₀⟩ := hex
  refine ⟨y₀, hy₀, ?_⟩
  have hle := classicalOutput_le_of_isLDP hq hP0 hP1 hR0 hR1 y₀
  have hpos_exp : 0 < Real.exp ε := Real.exp_pos ε
  by_contra hnot
  push Not at hnot
  have hr0 : classicalOutput R q y₀ = 0 :=
    le_antisymm hnot (classicalOutput_nonneg hR0 hq.1 y₀)
  rw [hr0, mul_zero] at hle
  linarith

/-- At `η = 1`, `classicalOutput (smoothedPointMass v 1 h) q y = q h y`. -/
theorem classicalOutput_smoothedPointMass_one {v b : ℕ} (h : Fin v)
    (q : Matrix (Fin v) (Fin b) ℝ) (y : Fin b) :
    classicalOutput (smoothedPointMass v 1 h) q y = q h y := by
  rw [classicalOutput_apply, Finset.sum_eq_single h]
  · simp
  · intro x _ hx; simp [hx.symm]
  · intro hmem; exact absurd (Finset.mem_univ h) hmem

/-- Decomposition `(qᵀ P^{h, η})_y = η q_{h, y} + (1 - η) (qᵀ P^0)_y`. -/
theorem classicalOutput_smoothedPointMass {v b : ℕ} (η : ℝ) (h : Fin v)
    (q : Matrix (Fin v) (Fin b) ℝ) (y : Fin b) :
    classicalOutput (smoothedPointMass v η h) q y =
      η * q h y + (1 - η) * classicalOutput (uniformDist v) q y := by
  rw [classicalOutput_apply, classicalOutput_apply, Finset.mul_sum]
  have hsplit : ∑ x : Fin v, smoothedPointMass v η h x * q x y =
      (∑ x : Fin v, (if h = x then η else 0) * q x y) +
        (∑ x : Fin v, ((1 - η) / v) * q x y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smoothedPointMass_apply, add_mul]
  rw [hsplit]
  congr 1
  · rw [Finset.sum_eq_single h]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro hmem; exact absurd (Finset.mem_univ h) hmem
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [uniformDist_apply]; ring

/-- Post-processing composition
`classicalOutput P (q * Φ) z = ∑ y, classicalOutput P q y * Φ y z`. -/
theorem classicalOutput_mul {v b c : ℕ} (P : Fin v → ℝ)
    (q : Matrix (Fin v) (Fin b) ℝ) (Φ : Matrix (Fin b) (Fin c) ℝ) (z : Fin c) :
    classicalOutput P (q * Φ) z = ∑ y : Fin b, classicalOutput P q y * Φ y z := by
  simp only [classicalOutput_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- Symmetric hypothesis-testing utility `S^η(Q) = min_{h ≠ h'} C(ρ_{h, η}, ρ_{h', η})` for a
quantum mechanism `Q`. -/
def quantumSymmUtility (v : ℕ) (η : ℝ) {d : ℕ} (Q : Fin v → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sInf ((fun p : Fin v × Fin v ↦
    quantumChernoff (ensembleState (smoothedPointMass v η p.1) Q)
      (ensembleState (smoothedPointMass v η p.2) Q)) '' {p : Fin v × Fin v | p.1 ≠ p.2})

/-- Definitional unfolding of `quantumSymmUtility`. -/
theorem quantumSymmUtility_def (v : ℕ) (η : ℝ) {d : ℕ} (Q : Fin v → Matrix (Fin d) (Fin d) ℂ) :
    quantumSymmUtility v η Q = sInf ((fun p : Fin v × Fin v ↦
      quantumChernoff (ensembleState (smoothedPointMass v η p.1) Q)
        (ensembleState (smoothedPointMass v η p.2) Q)) '' {p : Fin v × Fin v | p.1 ≠ p.2}) := rfl

/-- Asymmetric hypothesis-testing utility `A^η(Q) = min_h D(ρ_{h, η} ‖ ρ_0)` for a quantum
mechanism `Q`. -/
def quantumAsymmUtility (v : ℕ) (η : ℝ) {d : ℕ} (Q : Fin v → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sInf ((fun h : Fin v ↦
    (Matrix.relativeEntropy (ensembleState (smoothedPointMass v η h) Q)
      (ensembleState (uniformDist v) Q)).toReal) '' Set.univ)

/-- Definitional unfolding of `quantumAsymmUtility`. -/
theorem quantumAsymmUtility_def (v : ℕ) (η : ℝ) {d : ℕ} (Q : Fin v → Matrix (Fin d) (Fin d) ℂ) :
    quantumAsymmUtility v η Q = sInf ((fun h : Fin v ↦
      (Matrix.relativeEntropy (ensembleState (smoothedPointMass v η h) Q)
        (ensembleState (uniformDist v) Q)).toReal) '' Set.univ) := rfl

/-- Symmetric hypothesis-testing utility `S^η(q) = min_{h ≠ h'} C(qᵀ P^{h, η}, qᵀ P^{h', η})` for
a classical mechanism `q`. -/
def classicalSymmUtility (v : ℕ) (η : ℝ) {b : ℕ} (q : Matrix (Fin v) (Fin b) ℝ) : ℝ :=
  sInf ((fun p : Fin v × Fin v ↦
    classicalChernoff (classicalOutput (smoothedPointMass v η p.1) q)
      (classicalOutput (smoothedPointMass v η p.2) q)) '' {p : Fin v × Fin v | p.1 ≠ p.2})

/-- Definitional unfolding of `classicalSymmUtility`. -/
theorem classicalSymmUtility_def (v : ℕ) (η : ℝ) {b : ℕ} (q : Matrix (Fin v) (Fin b) ℝ) :
    classicalSymmUtility v η q = sInf ((fun p : Fin v × Fin v ↦
      classicalChernoff (classicalOutput (smoothedPointMass v η p.1) q)
        (classicalOutput (smoothedPointMass v η p.2) q)) '' {p : Fin v × Fin v | p.1 ≠ p.2}) :=
  rfl

/-- Asymmetric hypothesis-testing utility `A^η(q) = min_h D(qᵀ P^{h, η} ‖ qᵀ P^0)` for a
classical mechanism `q`. -/
def classicalAsymmUtility (v : ℕ) (η : ℝ) {b : ℕ} (q : Matrix (Fin v) (Fin b) ℝ) : ℝ :=
  sInf ((fun h : Fin v ↦
    classicalRelEnt (classicalOutput (smoothedPointMass v η h) q)
      (classicalOutput (uniformDist v) q)) '' Set.univ)

/-- Definitional unfolding of `classicalAsymmUtility`. -/
theorem classicalAsymmUtility_def (v : ℕ) (η : ℝ) {b : ℕ} (q : Matrix (Fin v) (Fin b) ℝ) :
    classicalAsymmUtility v η q = sInf ((fun h : Fin v ↦
      classicalRelEnt (classicalOutput (smoothedPointMass v η h) q)
        (classicalOutput (uniformDist v) q)) '' Set.univ) := rfl

/-- `classicalSymmUtility` agrees with `quantumSymmUtility` on `diagChannel q`. -/
theorem classicalSymmUtility_eq_quantum {v b : ℕ} (η : ℝ) (q : Matrix (Fin v) (Fin b) ℝ) :
    classicalSymmUtility v η q = quantumSymmUtility v η (diagChannel q) := by
  rw [classicalSymmUtility_def, quantumSymmUtility_def]
  congr 1
  refine Set.image_congr fun p _ ↦ ?_
  rw [← diagState_classicalOutput, ← diagState_classicalOutput, quantumChernoff_diagState]

/-- `classicalAsymmUtility` agrees with `quantumAsymmUtility` on `diagChannel q` for any row
stochastic matrix `q`. -/
theorem classicalAsymmUtility_eq_quantum {v b : ℕ} (hv : 1 ≤ v) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) {q : Matrix (Fin v) (Fin b) ℝ} (hq : IsRowStochastic q) :
    classicalAsymmUtility v η q = quantumAsymmUtility v η (diagChannel q) := by
  rw [classicalAsymmUtility_def, quantumAsymmUtility_def]
  congr 1
  refine Set.image_congr fun h _ ↦ ?_
  have hp0 : ∀ y, 0 ≤ classicalOutput (smoothedPointMass v η h) q y :=
    classicalOutput_nonneg (smoothedPointMass_nonneg hv hη0 hη1 h) hq
  have hr0 : ∀ y, 0 ≤ classicalOutput (uniformDist v) q y :=
    classicalOutput_nonneg (uniformDist_nonneg v) hq
  have hsupp : ∀ y, classicalOutput (uniformDist v) q y = 0 →
      classicalOutput (smoothedPointMass v η h) q y = 0 := by
    intro y hy
    have hle : classicalOutput (smoothedPointMass v η h) q y ≤
        v * classicalOutput (uniformDist v) q y := by
      rw [classicalOutput_apply, classicalOutput_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hmul := mul_le_mul_of_nonneg_right
        (smoothedPointMass_le_card_mul_uniformDist hv hη0 hη1 h x) (hq.1 x y)
      linarith
    rw [hy, mul_zero] at hle
    exact le_antisymm hle (hp0 y)
  rw [← diagState_classicalOutput, ← diagState_classicalOutput,
    relativeEntropy_diagState hp0 hr0 hsupp, EReal.toReal_coe]

/-- Optimal quantum privacy-utility trade-off (PUT) in symmetric hypothesis testing:
`S^η_Q(v, ε) = sup_{Q : ε-QLDP} S^η(Q)`. -/
def quantumSymmPUT (v : ℕ) (η ε : ℝ) : ℝ :=
  sSup {u : ℝ | ∃ (d : ℕ) (_ : 2 ≤ d) (Q : Fin v → Matrix (Fin d) (Fin d) ℂ),
    IsQLDP ε Q ∧ u = quantumSymmUtility v η Q}

/-- Definitional unfolding of `quantumSymmPUT`. -/
theorem quantumSymmPUT_def (v : ℕ) (η ε : ℝ) :
    quantumSymmPUT v η ε = sSup {u : ℝ | ∃ (d : ℕ) (_ : 2 ≤ d)
      (Q : Fin v → Matrix (Fin d) (Fin d) ℂ), IsQLDP ε Q ∧ u = quantumSymmUtility v η Q} := rfl

/-- Optimal quantum privacy-utility trade-off (PUT) in asymmetric hypothesis testing:
`A^η_Q(v, ε) = sup_{Q : ε-QLDP} A^η(Q)`. -/
def quantumAsymmPUT (v : ℕ) (η ε : ℝ) : ℝ :=
  sSup {u : ℝ | ∃ (d : ℕ) (_ : 2 ≤ d) (Q : Fin v → Matrix (Fin d) (Fin d) ℂ),
    IsQLDP ε Q ∧ u = quantumAsymmUtility v η Q}

/-- Definitional unfolding of `quantumAsymmPUT`. -/
theorem quantumAsymmPUT_def (v : ℕ) (η ε : ℝ) :
    quantumAsymmPUT v η ε = sSup {u : ℝ | ∃ (d : ℕ) (_ : 2 ≤ d)
      (Q : Fin v → Matrix (Fin d) (Fin d) ℂ), IsQLDP ε Q ∧ u = quantumAsymmUtility v η Q} := rfl

/-- Optimal classical privacy-utility trade-off (PUT) in symmetric hypothesis testing:
`S^η_C(v, ε) = sup_{q : ε-LDP} S^η(q)`. -/
def classicalSymmPUT (v : ℕ) (η ε : ℝ) : ℝ :=
  sSup {u : ℝ | ∃ (b : ℕ) (_ : 2 ≤ b) (q : Matrix (Fin v) (Fin b) ℝ),
    IsLDP ε q ∧ u = classicalSymmUtility v η q}

/-- Definitional unfolding of `classicalSymmPUT`. -/
theorem classicalSymmPUT_def (v : ℕ) (η ε : ℝ) :
    classicalSymmPUT v η ε = sSup {u : ℝ | ∃ (b : ℕ) (_ : 2 ≤ b)
      (q : Matrix (Fin v) (Fin b) ℝ), IsLDP ε q ∧ u = classicalSymmUtility v η q} := rfl

/-- Optimal classical privacy-utility trade-off (PUT) in asymmetric hypothesis testing:
`A^η_C(v, ε) = sup_{q : ε-LDP} A^η(q)`. -/
def classicalAsymmPUT (v : ℕ) (η ε : ℝ) : ℝ :=
  sSup {u : ℝ | ∃ (b : ℕ) (_ : 2 ≤ b) (q : Matrix (Fin v) (Fin b) ℝ),
    IsLDP ε q ∧ u = classicalAsymmUtility v η q}

/-- Definitional unfolding of `classicalAsymmPUT`. -/
theorem classicalAsymmPUT_def (v : ℕ) (η ε : ℝ) :
    classicalAsymmPUT v η ε = sSup {u : ℝ | ∃ (b : ℕ) (_ : 2 ≤ b)
      (q : Matrix (Fin v) (Fin b) ℝ), IsLDP ε q ∧ u = classicalAsymmUtility v η q} := rfl

private lemma offDiag_nonempty {v : ℕ} (hv : 2 ≤ v) :
    {p : Fin v × Fin v | p.1 ≠ p.2}.Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp [Fin.ext_iff]

/-- Every `ε`-QLDP mechanism has symmetric utility at most `ε` when `v ≥ 2`, `η ∈ [0, 1]`,
`ε ≥ 0`. -/
theorem quantumSymmUtility_le_eps {v d : ℕ} (hv : 2 ≤ v) {η ε : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hε : 0 ≤ ε) {Q : Fin v → Matrix (Fin d) (Fin d) ℂ} (hQ : IsQLDP ε Q) :
    quantumSymmUtility v η Q ≤ ε := by
  have hv1 : 1 ≤ v := by omega
  obtain ⟨⟨h₀, h₁⟩, hne⟩ := offDiag_nonempty hv
  let S : Set ℝ := (fun p : Fin v × Fin v ↦
    quantumChernoff (ensembleState (smoothedPointMass v η p.1) Q)
      (ensembleState (smoothedPointMass v η p.2) Q)) '' {p : Fin v × Fin v | p.1 ≠ p.2}
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    exact quantumChernoff_nonneg
      (isDensityMatrix_ensembleState (smoothedPointMass_nonneg hv1 hη0 hη1 p.1)
        (sum_smoothedPointMass hv1 η p.1) hQ.1)
      (isDensityMatrix_ensembleState (smoothedPointMass_nonneg hv1 hη0 hη1 p.2)
        (sum_smoothedPointMass hv1 η p.2) hQ.1)
  have hmem : quantumChernoff (ensembleState (smoothedPointMass v η h₀) Q)
      (ensembleState (smoothedPointMass v η h₁) Q) ∈ S := ⟨(h₀, h₁), hne, rfl⟩
  rw [quantumSymmUtility_def]
  refine (csInf_le hbdd hmem).trans ?_
  exact quantumChernoff_le_of_loewner hε
    (isDensityMatrix_ensembleState (smoothedPointMass_nonneg hv1 hη0 hη1 h₀)
      (sum_smoothedPointMass hv1 η h₀) hQ.1)
    (isDensityMatrix_ensembleState (smoothedPointMass_nonneg hv1 hη0 hη1 h₁)
      (sum_smoothedPointMass hv1 η h₁) hQ.1)
    (ensembleState_loewner_of_isQLDP hQ
      (smoothedPointMass_nonneg hv1 hη0 hη1 h₀) (sum_smoothedPointMass hv1 η h₀)
      (smoothedPointMass_nonneg hv1 hη0 hη1 h₁) (sum_smoothedPointMass hv1 η h₁))

/-- Every `ε`-QLDP mechanism has asymmetric utility at most `ε` when `v ≥ 1`, `η ∈ [0, 1]`. -/
theorem quantumAsymmUtility_le_eps {v d : ℕ} (hv : 1 ≤ v) {η ε : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {Q : Fin v → Matrix (Fin d) (Fin d) ℂ} (hQ : IsQLDP ε Q) :
    quantumAsymmUtility v η Q ≤ ε := by
  let h₀ : Fin v := ⟨0, hv⟩
  let S : Set ℝ := (fun h : Fin v ↦
    (Matrix.relativeEntropy (ensembleState (smoothedPointMass v η h) Q)
      (ensembleState (uniformDist v) Q)).toReal) '' Set.univ
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨h, _, rfl⟩
    have hρ := isDensityMatrix_ensembleState (smoothedPointMass_nonneg hv hη0 hη1 h)
      (sum_smoothedPointMass hv η h) hQ.1
    have hσ := isDensityMatrix_ensembleState (uniformDist_nonneg v)
      (sum_uniformDist hv) hQ.1
    have hnn := Matrix.PosSemidef.relativeEntropy_nonneg hρ.posSemidef hσ.posSemidef
      (hρ.trace.trans hσ.trace.symm)
    exact EReal.toReal_nonneg hnn
  rw [quantumAsymmUtility_def]
  refine (csInf_le hbdd ⟨h₀, Set.mem_univ h₀, rfl⟩).trans ?_
  exact (relativeEntropy_toReal_le_of_loewner
    (isDensityMatrix_ensembleState (smoothedPointMass_nonneg hv hη0 hη1 h₀)
      (sum_smoothedPointMass hv η h₀) hQ.1)
    (isDensityMatrix_ensembleState (uniformDist_nonneg v) (sum_uniformDist hv) hQ.1)
    (ensembleState_loewner_of_isQLDP hQ
      (smoothedPointMass_nonneg hv hη0 hη1 h₀) (sum_smoothedPointMass hv η h₀)
      (uniformDist_nonneg v) (sum_uniformDist hv))).2

/-- Every `ε`-LDP mechanism has symmetric utility at most `ε` when `v ≥ 2`, `η ∈ [0, 1]`,
`ε ≥ 0`. -/
theorem classicalSymmUtility_le_eps {v b : ℕ} (hv : 2 ≤ v) {η ε : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hε : 0 ≤ ε) {q : Matrix (Fin v) (Fin b) ℝ} (hq : IsLDP ε q) :
    classicalSymmUtility v η q ≤ ε := by
  rw [classicalSymmUtility_eq_quantum]
  exact quantumSymmUtility_le_eps hv hη0 hη1 hε ((isQLDP_diagChannel_iff ε q).mpr hq)

/-- Every `ε`-LDP mechanism has asymmetric utility at most `ε` when `v ≥ 1`, `η ∈ [0, 1]`. -/
theorem classicalAsymmUtility_le_eps {v b : ℕ} (hv : 1 ≤ v) {η ε : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {q : Matrix (Fin v) (Fin b) ℝ} (hq : IsLDP ε q) :
    classicalAsymmUtility v η q ≤ ε := by
  rw [classicalAsymmUtility_eq_quantum hv hη0 hη1 hq.1]
  exact quantumAsymmUtility_le_eps hv hη0 hη1 ((isQLDP_diagChannel_iff ε q).mpr hq)

/-- Trivial uniform-output mechanism `q_const x y = 1 / 2` in `ℝ^{v × 2}` is `ε`-LDP for `ε ≥ 0`
and achieves `0` symmetric and asymmetric utility. -/
theorem exists_trivial_isLDP (v : ℕ) (η : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ q : Matrix (Fin v) (Fin 2) ℝ,
      IsLDP ε q ∧ classicalSymmUtility v η q = 0 ∧ classicalAsymmUtility v η q = 0 := by
  let q : Matrix (Fin v) (Fin 2) ℝ := fun _ _ ↦ (1 : ℝ) / 2
  have hrow : IsRowStochastic q := ⟨fun _ _ ↦ by norm_num, fun _ ↦ by simp [q]⟩
  have hldp : IsLDP ε q := ⟨hrow, fun _ _ _ ↦ by
    dsimp only [q]
    calc (1 : ℝ) / 2 = 1 * (1 / 2) := (one_mul _).symm
      _ ≤ Real.exp ε * (1 / 2) := mul_le_mul_of_nonneg_right (Real.one_le_exp hε) (by norm_num)⟩
  refine ⟨q, hldp, ?_, ?_⟩
  · by_cases hv : 2 ≤ v
    · have hv1 : 1 ≤ v := by omega
      have hout : ∀ h y, classicalOutput (smoothedPointMass v η h) q y = 1 / 2 := fun h y ↦ by
        rw [classicalOutput_apply]
        simp_rw [q, ← Finset.sum_mul, sum_smoothedPointMass hv1 η h, one_mul]
      have hchern : ∀ p : Fin v × Fin v,
          classicalChernoff (classicalOutput (smoothedPointMass v η p.1) q)
            (classicalOutput (smoothedPointMass v η p.2) q) = 0 := fun p ↦ by
        rw [classicalChernoff_def]
        have himg : ((fun s : ℝ ↦ ∑ y : Fin 2,
            classicalOutput (smoothedPointMass v η p.1) q y ^ s *
              classicalOutput (smoothedPointMass v η p.2) q y ^ (1 - s)) '' Icc 0 1) = {1} := by
          ext u
          simp only [mem_image, mem_singleton_iff]
          refine ⟨?_, fun hu ↦ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
          · rintro ⟨s, _, rfl⟩
            simp_rw [hout, ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), add_sub_cancel,
              Real.rpow_one]
            simp
          · rw [hu]
            simp_rw [hout, ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), add_sub_cancel,
              Real.rpow_one]
            simp
        rw [himg, csInf_singleton, Real.log_one, neg_zero]
      rw [classicalSymmUtility_def]
      have himg2 : ((fun p : Fin v × Fin v ↦
          classicalChernoff (classicalOutput (smoothedPointMass v η p.1) q)
            (classicalOutput (smoothedPointMass v η p.2) q)) '' {p : Fin v × Fin v | p.1 ≠ p.2}) =
          {0} := by
        ext u
        simp only [mem_image, mem_singleton_iff]
        refine ⟨by rintro ⟨p, _, rfl⟩; exact hchern p, fun hu ↦ ?_⟩
        obtain ⟨p, hp⟩ := offDiag_nonempty hv
        exact ⟨p, hp, hu ▸ hchern p⟩
      rw [himg2, csInf_singleton]
    · have hemp : {p : Fin v × Fin v | p.1 ≠ p.2} = ∅ := by
        ext ⟨a, b⟩
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
        omega
      rw [classicalSymmUtility_def, hemp, image_empty, Real.sInf_empty]
  · by_cases hv1 : 1 ≤ v
    · have hout : ∀ P : Fin v → ℝ, ∑ x, P x = 1 → ∀ y, classicalOutput P q y = 1 / 2 :=
        fun P hP y ↦ by
          rw [classicalOutput_apply]
          simp_rw [q, ← Finset.sum_mul, hP, one_mul]
      have hrel : ∀ h : Fin v,
          classicalRelEnt (classicalOutput (smoothedPointMass v η h) q)
            (classicalOutput (uniformDist v) q) = 0 := fun h ↦ by
        rw [classicalRelEnt_def]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        rw [hout _ (sum_smoothedPointMass hv1 η h) y, hout _ (sum_uniformDist hv1) y,
          div_self (by norm_num), Real.log_one, mul_zero]
      rw [classicalAsymmUtility_def]
      have himg : ((fun h : Fin v ↦
          classicalRelEnt (classicalOutput (smoothedPointMass v η h) q)
            (classicalOutput (uniformDist v) q)) '' Set.univ) = {0} := by
        ext u
        simp only [mem_image, mem_univ, true_and, mem_singleton_iff]
        exact ⟨by rintro ⟨h, rfl⟩; exact hrel h,
          fun hu ↦ ⟨⟨0, hv1⟩, hu ▸ hrel ⟨0, hv1⟩⟩⟩
      rw [himg, csInf_singleton]
    · have hemp : (Set.univ : Set (Fin v)) = ∅ := by
        ext a; exact absurd a.2 (by omega)
      rw [classicalAsymmUtility_def, hemp, image_empty, Real.sInf_empty]

/-- Boundedness and nonemptiness of the feasible utility set for `quantumSymmPUT`. -/
theorem quantumSymmPUT_nonempty_bddAbove {v : ℕ} (hv : 2 ≤ v) {η ε : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (hε : 0 ≤ ε) :
    {u : ℝ | ∃ (d : ℕ) (_ : 2 ≤ d) (Q : Fin v → Matrix (Fin d) (Fin d) ℂ),
      IsQLDP ε Q ∧ u = quantumSymmUtility v η Q}.Nonempty ∧
    BddAbove {u : ℝ | ∃ (d : ℕ) (_ : 2 ≤ d) (Q : Fin v → Matrix (Fin d) (Fin d) ℂ),
      IsQLDP ε Q ∧ u = quantumSymmUtility v η Q} := by
  refine ⟨?_, ⟨ε, ?_⟩⟩
  · obtain ⟨q, hq, _⟩ := exists_trivial_isLDP v η hε
    exact ⟨_, 2, le_rfl, diagChannel q, (isQLDP_diagChannel_iff ε q).mpr hq, rfl⟩
  · rintro _ ⟨d, _, Q, hQ, rfl⟩
    exact quantumSymmUtility_le_eps hv hη0 hη1 hε hQ

/-- Boundedness and nonemptiness of the feasible utility set for `quantumAsymmPUT`. -/
theorem quantumAsymmPUT_nonempty_bddAbove {v : ℕ} (hv : 1 ≤ v) {η ε : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (hε : 0 ≤ ε) :
    {u : ℝ | ∃ (d : ℕ) (_ : 2 ≤ d) (Q : Fin v → Matrix (Fin d) (Fin d) ℂ),
      IsQLDP ε Q ∧ u = quantumAsymmUtility v η Q}.Nonempty ∧
    BddAbove {u : ℝ | ∃ (d : ℕ) (_ : 2 ≤ d) (Q : Fin v → Matrix (Fin d) (Fin d) ℂ),
      IsQLDP ε Q ∧ u = quantumAsymmUtility v η Q} := by
  refine ⟨?_, ⟨ε, ?_⟩⟩
  · obtain ⟨q, hq, _⟩ := exists_trivial_isLDP v η hε
    exact ⟨_, 2, le_rfl, diagChannel q, (isQLDP_diagChannel_iff ε q).mpr hq, rfl⟩
  · rintro _ ⟨d, _, Q, hQ, rfl⟩
    exact quantumAsymmUtility_le_eps hv hη0 hη1 hQ

/-- Boundedness and nonemptiness of the feasible utility set for `classicalSymmPUT`. -/
theorem classicalSymmPUT_nonempty_bddAbove {v : ℕ} (hv : 2 ≤ v) {η ε : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (hε : 0 ≤ ε) :
    {u : ℝ | ∃ (b : ℕ) (_ : 2 ≤ b) (q : Matrix (Fin v) (Fin b) ℝ),
      IsLDP ε q ∧ u = classicalSymmUtility v η q}.Nonempty ∧
    BddAbove {u : ℝ | ∃ (b : ℕ) (_ : 2 ≤ b) (q : Matrix (Fin v) (Fin b) ℝ),
      IsLDP ε q ∧ u = classicalSymmUtility v η q} := by
  refine ⟨?_, ⟨ε, ?_⟩⟩
  · obtain ⟨q, hq, _⟩ := exists_trivial_isLDP v η hε
    exact ⟨_, 2, le_rfl, q, hq, rfl⟩
  · rintro _ ⟨b, _, q, hq, rfl⟩
    exact classicalSymmUtility_le_eps hv hη0 hη1 hε hq

/-- Boundedness and nonemptiness of the feasible utility set for `classicalAsymmPUT`. -/
theorem classicalAsymmPUT_nonempty_bddAbove {v : ℕ} (hv : 1 ≤ v) {η ε : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (hε : 0 ≤ ε) :
    {u : ℝ | ∃ (b : ℕ) (_ : 2 ≤ b) (q : Matrix (Fin v) (Fin b) ℝ),
      IsLDP ε q ∧ u = classicalAsymmUtility v η q}.Nonempty ∧
    BddAbove {u : ℝ | ∃ (b : ℕ) (_ : 2 ≤ b) (q : Matrix (Fin v) (Fin b) ℝ),
      IsLDP ε q ∧ u = classicalAsymmUtility v η q} := by
  refine ⟨?_, ⟨ε, ?_⟩⟩
  · obtain ⟨q, hq, _⟩ := exists_trivial_isLDP v η hε
    exact ⟨_, 2, le_rfl, q, hq, rfl⟩
  · rintro _ ⟨b, _, q, hq, rfl⟩
    exact classicalAsymmUtility_le_eps hv hη0 hη1 hq

/-- Lower bound `quantumSymmUtility v η Q ≤ quantumSymmPUT v η ε` for any `ε`-QLDP `Q` (`d ≥ 2`). -/
theorem quantumSymmUtility_le_PUT {v d : ℕ} (hv : 2 ≤ v) (hd : 2 ≤ d) {η ε : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hε : 0 ≤ ε)
    {Q : Fin v → Matrix (Fin d) (Fin d) ℂ} (hQ : IsQLDP ε Q) :
    quantumSymmUtility v η Q ≤ quantumSymmPUT v η ε := by
  rw [quantumSymmPUT_def]
  exact le_csSup (quantumSymmPUT_nonempty_bddAbove hv hη0 hη1 hε).2 ⟨d, hd, Q, hQ, rfl⟩

/-- Lower bound `quantumAsymmUtility v η Q ≤ quantumAsymmPUT v η ε` for any `ε`-QLDP `Q`
(`d ≥ 2`). -/
theorem quantumAsymmUtility_le_PUT {v d : ℕ} (hv : 1 ≤ v) (hd : 2 ≤ d) {η ε : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hε : 0 ≤ ε)
    {Q : Fin v → Matrix (Fin d) (Fin d) ℂ} (hQ : IsQLDP ε Q) :
    quantumAsymmUtility v η Q ≤ quantumAsymmPUT v η ε := by
  rw [quantumAsymmPUT_def]
  exact le_csSup (quantumAsymmPUT_nonempty_bddAbove hv hη0 hη1 hε).2 ⟨d, hd, Q, hQ, rfl⟩

/-- Lower bound `classicalSymmUtility v η q ≤ classicalSymmPUT v η ε` for any `ε`-LDP `q`
(`b ≥ 2`). -/
theorem classicalSymmUtility_le_PUT {v b : ℕ} (hv : 2 ≤ v) (hb : 2 ≤ b) {η ε : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hε : 0 ≤ ε)
    {q : Matrix (Fin v) (Fin b) ℝ} (hq : IsLDP ε q) :
    classicalSymmUtility v η q ≤ classicalSymmPUT v η ε := by
  rw [classicalSymmPUT_def]
  exact le_csSup (classicalSymmPUT_nonempty_bddAbove hv hη0 hη1 hε).2 ⟨b, hb, q, hq, rfl⟩

/-- Lower bound `classicalAsymmUtility v η q ≤ classicalAsymmPUT v η ε` for any `ε`-LDP `q`
(`b ≥ 2`). -/
theorem classicalAsymmUtility_le_PUT {v b : ℕ} (hv : 1 ≤ v) (hb : 2 ≤ b) {η ε : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hε : 0 ≤ ε)
    {q : Matrix (Fin v) (Fin b) ℝ} (hq : IsLDP ε q) :
    classicalAsymmUtility v η q ≤ classicalAsymmPUT v η ε := by
  rw [classicalAsymmPUT_def]
  exact le_csSup (classicalAsymmPUT_nonempty_bddAbove hv hη0 hη1 hε).2 ⟨b, hb, q, hq, rfl⟩

/-- Classical symmetric PUT is at most quantum symmetric PUT (`S^η_C(v, ε) ≤ S^η_Q(v, ε)`). -/
theorem classicalSymmPUT_le_quantumSymmPUT {v : ℕ} (hv : 2 ≤ v) {η ε : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hε : 0 ≤ ε) :
    classicalSymmPUT v η ε ≤ quantumSymmPUT v η ε := by
  rw [classicalSymmPUT_def]
  refine csSup_le (classicalSymmPUT_nonempty_bddAbove hv hη0 hη1 hε).1 ?_
  rintro _ ⟨b, hb, q, hq, rfl⟩
  rw [classicalSymmUtility_eq_quantum]
  exact quantumSymmUtility_le_PUT hv hb hη0 hη1 hε ((isQLDP_diagChannel_iff ε q).mpr hq)

/-- Classical asymmetric PUT is at most quantum asymmetric PUT (`A^η_C(v, ε) ≤ A^η_Q(v, ε)`). -/
theorem classicalAsymmPUT_le_quantumAsymmPUT {v : ℕ} (hv : 1 ≤ v) {η ε : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hε : 0 ≤ ε) :
    classicalAsymmPUT v η ε ≤ quantumAsymmPUT v η ε := by
  rw [classicalAsymmPUT_def]
  refine csSup_le (classicalAsymmPUT_nonempty_bddAbove hv hη0 hη1 hε).1 ?_
  rintro _ ⟨b, hb, q, hq, rfl⟩
  rw [classicalAsymmUtility_eq_quantum hv hη0 hη1 hq.1]
  exact quantumAsymmUtility_le_PUT hv hb hη0 hη1 hε ((isQLDP_diagChannel_iff ε q).mpr hq)

/-- Auxiliary denominator `f(v, k, ε) = (k e^ε + (v - k)) / v` appearing in the classical PUT
expressions. -/
def cputDenom (v k : ℕ) (ε : ℝ) : ℝ :=
  ((k : ℝ) * Real.exp ε + ((v : ℝ) - k)) / v

/-- Definitional unfolding of `cputDenom`. -/
theorem cputDenom_def (v k : ℕ) (ε : ℝ) :
    cputDenom v k ε = ((k : ℝ) * Real.exp ε + ((v : ℝ) - k)) / v := rfl

/-- Auxiliary quantity `Δ_1(v, k, η, ε) = η e^ε + (1 - η) f(v, k, ε)`. -/
def cputDelta1 (v k : ℕ) (η ε : ℝ) : ℝ :=
  η * Real.exp ε + (1 - η) * cputDenom v k ε

/-- Definitional unfolding of `cputDelta1`. -/
theorem cputDelta1_def (v k : ℕ) (η ε : ℝ) :
    cputDelta1 v k η ε = η * Real.exp ε + (1 - η) * cputDenom v k ε := rfl

/-- Auxiliary quantity `Δ_2(v, k, η, ε) = η + (1 - η) f(v, k, ε)`. -/
def cputDelta2 (v k : ℕ) (η ε : ℝ) : ℝ :=
  η + (1 - η) * cputDenom v k ε

/-- Definitional unfolding of `cputDelta2`. -/
theorem cputDelta2_def (v k : ℕ) (η ε : ℝ) :
    cputDelta2 v k η ε = η + (1 - η) * cputDenom v k ε := rfl

/-- Auxiliary numerator `F(v, k, η, ε) = k Δ_1 log Δ_1 + (v - k) Δ_2 log Δ_2 - v f log f`. -/
def cputNum (v k : ℕ) (η ε : ℝ) : ℝ :=
  (k : ℝ) * (cputDelta1 v k η ε * Real.log (cputDelta1 v k η ε)) +
    ((v : ℝ) - k) * (cputDelta2 v k η ε * Real.log (cputDelta2 v k η ε)) -
    (v : ℝ) * (cputDenom v k ε * Real.log (cputDenom v k ε))

/-- Definitional unfolding of `cputNum`. -/
theorem cputNum_def (v k : ℕ) (η ε : ℝ) :
    cputNum v k η ε =
      (k : ℝ) * (cputDelta1 v k η ε * Real.log (cputDelta1 v k η ε)) +
        ((v : ℝ) - k) * (cputDelta2 v k η ε * Real.log (cputDelta2 v k η ε)) -
        (v : ℝ) * (cputDenom v k ε * Real.log (cputDenom v k ε)) := rfl

/-- Analytical upper bound `\overline{S^η_C}(v, ε)` on the classical symmetric PUT. -/
def classicalSymmUpperBound (v : ℕ) (η ε : ℝ) : ℝ :=
  -Real.log (1 - (((v : ℝ) + η ^ 2 - 1) * (Real.exp (ε / 2) - 1) ^ 2 /
    ((v : ℝ) ^ 2 * ((v : ℝ) - 1))) *
    ((Finset.range (v + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos v)⟩
      fun k ↦ ((k : ℝ) * ((v : ℝ) - k)) / cputDenom v k ε))

/-- Definitional unfolding of `classicalSymmUpperBound`. -/
theorem classicalSymmUpperBound_def (v : ℕ) (η ε : ℝ) :
    classicalSymmUpperBound v η ε =
      -Real.log (1 - (((v : ℝ) + η ^ 2 - 1) * (Real.exp (ε / 2) - 1) ^ 2 /
        ((v : ℝ) ^ 2 * ((v : ℝ) - 1))) *
        ((Finset.range (v + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos v)⟩
          fun k ↦ ((k : ℝ) * ((v : ℝ) - k)) / cputDenom v k ε)) := rfl

/-- Analytical expression `max_{k ∈ [0:v]} F(v, k, η, ε) / (v f(v, k, ε))` for the classical
asymmetric PUT. -/
def classicalAsymmFormula (v : ℕ) (η ε : ℝ) : ℝ :=
  (Finset.range (v + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos v)⟩
    fun k ↦ cputNum v k η ε / ((v : ℝ) * cputDenom v k ε)

/-- Definitional unfolding of `classicalAsymmFormula`. -/
theorem classicalAsymmFormula_def (v : ℕ) (η ε : ℝ) :
    classicalAsymmFormula v η ε =
      (Finset.range (v + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos v)⟩
        fun k ↦ cputNum v k η ε / ((v : ℝ) * cputDenom v k ε) := rfl

/-- Positivity of `cputDenom v k ε` for `1 ≤ v` and `k ≤ v`. -/
theorem cputDenom_pos {v k : ℕ} (hv : 1 ≤ v) (hk : k ≤ v) (ε : ℝ) :
    0 < cputDenom v k ε := by
  rw [cputDenom_def]
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hk_le : (k : ℝ) ≤ v := by exact_mod_cast hk
  have hexp : 0 < Real.exp ε := Real.exp_pos ε
  rcases hk.eq_or_lt with rfl | hk_lt
  · have hnum : 0 < (k : ℝ) * Real.exp ε + ((k : ℝ) - k) := by
      rw [sub_self, add_zero]
      exact mul_pos hv_pos hexp
    exact div_pos hnum hv_pos
  · have hvk : (0 : ℝ) < (v : ℝ) - k := sub_pos.mpr (by exact_mod_cast hk_lt)
    have hnum : 0 < (k : ℝ) * Real.exp ε + ((v : ℝ) - k) :=
      add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg k) hexp.le) hvk
    exact div_pos hnum hv_pos

/-- Positivity of `cputDelta1 v k η ε` for `1 ≤ v`, `k ≤ v`, `0 < η`, `η ≤ 1`. -/
theorem cputDelta1_pos {v k : ℕ} (hv : 1 ≤ v) (hk : k ≤ v) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1) (ε : ℝ) : 0 < cputDelta1 v k η ε := by
  rw [cputDelta1_def]
  exact add_pos_of_pos_of_nonneg (mul_pos hη0 (Real.exp_pos ε))
    (mul_nonneg (sub_nonneg.mpr hη1) (cputDenom_pos hv hk ε).le)

/-- Positivity of `cputDelta2 v k η ε` for `1 ≤ v`, `k ≤ v`, `0 < η`, `η ≤ 1`. -/
theorem cputDelta2_pos {v k : ℕ} (hv : 1 ≤ v) (hk : k ≤ v) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1) (ε : ℝ) : 0 < cputDelta2 v k η ε := by
  rw [cputDelta2_def]
  exact add_pos_of_pos_of_nonneg hη0
    (mul_nonneg (sub_nonneg.mpr hη1) (cputDenom_pos hv hk ε).le)

/-- Boundary evaluation `cputNum v 0 η ε = 0` for `1 ≤ v`. -/
theorem cputNum_zero {v : ℕ} (hv : 1 ≤ v) (η ε : ℝ) : cputNum v 0 η ε = 0 := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf : cputDenom v 0 ε = 1 := by
    rw [cputDenom_def]
    simp [div_self hv_ne]
  have hd2 : cputDelta2 v 0 η ε = 1 := by
    rw [cputDelta2_def, hf]
    ring
  rw [cputNum_def, hf, hd2]
  simp

/-- Boundary evaluation `cputNum v v η ε = 0` for `1 ≤ v`. -/
theorem cputNum_self {v : ℕ} (hv : 1 ≤ v) (η ε : ℝ) : cputNum v v η ε = 0 := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf : cputDenom v v ε = Real.exp ε := by
    rw [cputDenom_def]
    simp [mul_div_cancel_left₀ _ hv_ne]
  have hd1 : cputDelta1 v v η ε = Real.exp ε := by
    rw [cputDelta1_def, hf]
    ring
  rw [cputNum_def, hf, hd1]
  simp

end ProblemFormulation

end Papers.arxiv_2501_10152

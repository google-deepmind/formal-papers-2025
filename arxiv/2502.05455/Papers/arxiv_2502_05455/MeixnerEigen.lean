module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Exactly solvable
   multicomponent spinless fermions", arXiv:2502.05455 (v2), https://arxiv.org/abs/2502.05455v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05455.MeixnerPoly
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Multivariate Meixner Hamiltonian, Orthonormal Eigenfunctions, and Summability

Formalizes the second half of Section 3.1 of `arXiv:2502.05455v2` (`main.tex` lines 420–491,
equations `(3.5)`–`(3.13)` and `(I.4.14)`–`(I.4.20)`): birth-and-death Hamiltonian `meixnerHam`,
normalized eigenfunctions `meixnerPhi`, eigenvalue equation, orthonormality, completeness, and
absolute summability bounds supporting the §3.2 infinite-lattice fermion system.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2502_05455

open scoped Matrix

public section

noncomputable section

section HamiltonianAndEigenfunctions

/-- Birth rate `B_i(x) = β + |x|`. -/
def meixnerBirth {n : ℕ} (β : ℝ) (x : Fin n → ℕ) : ℝ := β + ∑ i, (x i : ℝ)

theorem meixnerBirth_def {n : ℕ} (β : ℝ) (x : Fin n → ℕ) :
    meixnerBirth β x = β + ∑ i, (x i : ℝ) := (rfl)

/-- Death rate `D_i(x) = c_i⁻¹ x_i`. -/
def meixnerDeath {n : ℕ} (c : Fin n → ℝ) (i : Fin n) (x : Fin n → ℕ) : ℝ :=
  (c i)⁻¹ * (x i : ℝ)

theorem meixnerDeath_def {n : ℕ} (c : Fin n → ℝ) (i : Fin n) (x : Fin n → ℕ) :
    meixnerDeath c i x = (c i)⁻¹ * (x i : ℝ) := (rfl)

/-- Symmetric birth-and-death Hamiltonian `H(x, y)` on `Fin n → ℕ`. -/
def meixnerHam {n : ℕ} (β : ℝ) (c : Fin n → ℝ) (x y : Fin n → ℕ) : ℝ :=
  ∑ j : Fin n,
    ((if x = y then meixnerBirth β x + meixnerDeath c j x else 0) -
     (if latticeStepUp x j = y then
       Real.sqrt (meixnerBirth β x * meixnerDeath c j (latticeStepUp x j)) else 0) -
     (if 0 < x j then
       if latticeStepDown x j = y then
         Real.sqrt (meixnerBirth β (latticeStepDown x j) * meixnerDeath c j x) else 0
     else 0))

theorem meixnerHam_def {n : ℕ} (β : ℝ) (c : Fin n → ℝ) (x y : Fin n → ℕ) :
    meixnerHam β c x y =
      ∑ j : Fin n,
        ((if x = y then meixnerBirth β x + meixnerDeath c j x else 0) -
         (if latticeStepUp x j = y then
           Real.sqrt (meixnerBirth β x * meixnerDeath c j (latticeStepUp x j)) else 0) -
         (if 0 < x j then
           if latticeStepDown x j = y then
             Real.sqrt (meixnerBirth β (latticeStepDown x j) * meixnerDeath c j x) else 0
         else 0)) := (rfl)

private lemma meixnerHam_offDiag_swap {n : ℕ} (β : ℝ) (c : Fin n → ℝ)
    (x y : Fin n → ℕ) (j : Fin n) :
    (if latticeStepUp x j = y then
        Real.sqrt (meixnerBirth β x * meixnerDeath c j (latticeStepUp x j)) else 0) =
      if 0 < y j then
        if latticeStepDown y j = x then
          Real.sqrt (meixnerBirth β (latticeStepDown y j) * meixnerDeath c j y) else 0
      else 0 := by
  by_cases hxy : latticeStepUp x j = y
  · obtain ⟨hy, rfl⟩ := (latticeStepUp_eq_iff x y j).1 hxy
    simp [hy, latticeStepUp_latticeStepDown y j hy]
  · simp only [hxy, ite_false]
    by_cases hy : 0 < y j
    · simp [hy, show latticeStepDown y j ≠ x from
        fun h ↦ hxy ((latticeStepUp_eq_iff x y j).2 ⟨hy, h.symm⟩)]
    · simp [hy]

theorem meixnerHam_symm {n : ℕ} (β : ℝ) (c : Fin n → ℝ) (x y : Fin n → ℕ) :
    meixnerHam β c x y = meixnerHam β c y x := by
  rw [meixnerHam_def, meixnerHam_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd : (if x = y then meixnerBirth β x + meixnerDeath c j x else 0) =
      if y = x then meixnerBirth β y + meixnerDeath c j y else 0 := by
    by_cases h : x = y <;> simp [h, eq_comm]
  rw [hd, meixnerHam_offDiag_swap β c x y j, ← meixnerHam_offDiag_swap β c y x j]; ring

theorem meixnerHam_eq_zero_of_not_mem_meixnerNeighbors {n : ℕ} (β : ℝ) (c : Fin n → ℝ)
    {x y : Fin n → ℕ} (hx : x ∉ meixnerNeighbors y) : meixnerHam β c x y = 0 := by
  rw [meixnerHam_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : x ≠ y := fun h ↦ hx (h ▸ mem_meixnerNeighbors_self y)
  have hup : latticeStepUp x j ≠ y := fun h ↦
    hx ((latticeStepUp_eq_iff x y j).1 h |>.2 ▸ latticeStepDown_mem_meixnerNeighbors y j)
  by_cases hxj : 0 < x j
  · have hdn : latticeStepDown x j ≠ y := fun h ↦
      hx ((latticeStepDown_eq_iff x y j hxj).1 h ▸ latticeStepUp_mem_meixnerNeighbors y j)
    simp [hne, hup, hxj, hdn]
  · simp [hne, hup, hxj]

theorem meixnerHam_eq_zero_of_snd_not_mem_meixnerNeighbors {n : ℕ} (β : ℝ) (c : Fin n → ℝ)
    {x y : Fin n → ℕ} (hy : y ∉ meixnerNeighbors x) : meixnerHam β c x y = 0 := by
  rw [meixnerHam_symm]; exact meixnerHam_eq_zero_of_not_mem_meixnerNeighbors β c hy

private lemma aomotoPolyGeneral_poly_in_beta {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ)
    (y m : Fin n → ℕ) :
    ∃ P : Polynomial ℝ, ∀ (β : ℝ), (∀ k ≤ ∑ j, m j, (ascPochhammer ℝ k).eval β ≠ 0) →
      P.eval β = (ascPochhammer ℝ (∑ j, m j)).eval β * aomotoPolyGeneral β u y m := by
  refine ⟨∑ c ∈ cMatFinset n (∑ j, m j),
    Polynomial.C ((∏ i, (ascPochhammer ℝ (∑ j, c i j)).eval (-(y i : ℝ))) *
      (∏ j, (ascPochhammer ℝ (∑ i, c i j)).eval (-(m j : ℝ))) *
      ((∏ i, ∏ j, u i j ^ c i j) / (∏ i, ∏ j, ((c i j).factorial : ℝ)))) *
    (ascPochhammer ℝ (∑ j, m j - ∑ i, ∑ j, c i j)).comp
      (Polynomial.X + Polynomial.C ((∑ i, ∑ j, c i j : ℕ) : ℝ)), fun β hβ ↦ ?_⟩
  rw [ascPochhammer_eval_mul_aomotoPolyGeneral β u y m hβ]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

theorem aomotoPolyGeneral_meixner_eig {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (x m : Fin n → ℕ) :
    ∑ j : Fin n,
      (meixnerBirth β x *
          (meixnerPoly β c hc hc_inj x m -
            meixnerPoly β c hc hc_inj (latticeStepUp x j) m) +
        if 0 < x j then
          meixnerDeath c j x *
            (meixnerPoly β c hc hc_inj x m -
              meixnerPoly β c hc hc_inj (latticeStepDown x j) m)
        else 0) =
      meixnerEnergy hc hc_inj m * meixnerPoly β c hc hc_inj x m := by
  classical
  let u : Matrix (Fin n) (Fin n) ℝ := meixnerU c hc hc_inj
  let M : ℕ := ∑ j, m j
  let P : (Fin n → ℕ) → Polynomial ℝ := fun y ↦ (aomotoPolyGeneral_poly_in_beta u y m).choose
  have hP : ∀ y (b : ℝ), (∀ k ≤ M, (ascPochhammer ℝ k).eval b ≠ 0) →
      (P y).eval b = (ascPochhammer ℝ M).eval b * aomotoPolyGeneral b u y m :=
    fun y ↦ (aomotoPolyGeneral_poly_in_beta u y m).choose_spec
  let PLHS : Polynomial ℝ := ∑ j : Fin n,
    ((Polynomial.X + Polynomial.C (∑ i, (x i : ℝ))) * (P x - P (latticeStepUp x j)) +
      if 0 < x j then Polynomial.C ((c j)⁻¹ * (x j : ℝ)) * (P x - P (latticeStepDown x j))
      else 0)
  let PRHS : Polynomial ℝ := Polynomial.C (meixnerEnergy hc hc_inj m) * P x
  have hPLHS_eval : ∀ b : ℝ, PLHS.eval b = ∑ j : Fin n,
      ((b + ∑ i, (x i : ℝ)) * ((P x).eval b - (P (latticeStepUp x j)).eval b) +
        if 0 < x j then
          (c j)⁻¹ * (x j : ℝ) * ((P x).eval b - (P (latticeStepDown x j)).eval b)
        else 0) := fun b ↦ by
    simp only [PLHS, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hxj : 0 < x j <;>
      simp only [hxj, ite_true, ite_false, add_zero, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hcol : ∀ k, ∑ j, u j k = -(meixnerLam hc hc_inj k) := fun k ↦ by
    have ht : ∀ j,
        u j k = -(meixnerLam hc hc_inj k) * (1 / ((c j)⁻¹ - meixnerLam hc hc_inj k)) :=
      fun j ↦ by
        have hsw : meixnerLam hc hc_inj k - (c j)⁻¹ = -((c j)⁻¹ - meixnerLam hc hc_inj k) := by
          ring
        dsimp [u]; rw [meixnerU_def, hsw, div_neg]; ring
    simp_rw [ht, ← Finset.mul_sum, meixnerLam_secular hc hc_inj k, mul_one]
  have heq_mat : ∀ j k, -(c j)⁻¹ * u j k = -(-(meixnerLam hc hc_inj k) * (1 - u j k)) := by
    intro j k; dsimp [u]; rw [meixnerU_def]
    have hne : (c j)⁻¹ - meixnerLam hc hc_inj k ≠ 0 :=
      sub_ne_zero.2 (meixnerLam_ne_pole hc hc_inj j k)
    have hsw : meixnerLam hc hc_inj k - (c j)⁻¹ = -((c j)⁻¹ - meixnerLam hc hc_inj k) := by ring
    have := inv_mul_cancel₀ (hc j).ne'
    rw [hsw, div_neg]; field_simp [hne]; ring
  have hpeq : PLHS = PRHS := by
    refine Polynomial.eq_of_infinite_eval_eq PLHS PRHS ?_
    let B : ℕ := max (∑ i, x i) M + 1
    have hsub : Set.range (fun k : ℕ ↦ -(((k + B : ℕ) : ℝ))) ⊆
        { b : ℝ | PLHS.eval b = PRHS.eval b } := by
      rintro _ ⟨k, rfl⟩
      let N : ℕ := k + B
      have hxN : ∑ i, x i < N := by dsimp [N, B]; omega
      have hxN_le : ∑ i, x i ≤ N := hxN.le
      have hmN : M ≤ N := by dsimp [N, B]; omega
      have hNne : ∀ r ≤ M, (ascPochhammer ℝ r).eval (-(N : ℝ)) ≠ 0 :=
        fun _ hr ↦ ascPochhammer_eval_neg_nat_ne_zero (hr.trans hmN)
      have heig := aomotoPolyFinite_krawtchouk_eig (N := N) (fun j ↦ -(meixnerLam hc hc_inj j))
        (fun j ↦ -(c j)⁻¹) u hcol heq_mat ⟨x, hxN_le⟩ ⟨m, hmN⟩
      have hA_val : aomotoPolyFinite N u x m = aomotoPolyGeneral (-(N : ℝ)) u x m :=
        aomotoPolyFinite_eq_aomotoPolyGeneral N u (min_le_right _ _ |>.trans hmN)
      have hA_up : ∀ j, aomotoPolyFinite N u (siteStepUp ⟨x, hxN_le⟩ j hxN).val m =
          aomotoPolyGeneral (-(N : ℝ)) u (latticeStepUp x j) m := fun j ↦ by
        rw [aomotoPolyFinite_eq_aomotoPolyGeneral N u (min_le_right _ _ |>.trans hmN)]
        congr 2; ext i; by_cases hi : i = j <;> simp [siteStepUp_val, hi]
      have hA_dn : ∀ j (hxj : 0 < x j),
          aomotoPolyFinite N u (siteStepDown ⟨x, hxN_le⟩ j hxj).val m =
            aomotoPolyGeneral (-(N : ℝ)) u (latticeStepDown x j) m := fun j hxj ↦ by
        rw [aomotoPolyFinite_eq_aomotoPolyGeneral N u (min_le_right _ _ |>.trans hmN)]
        congr 2; ext i; by_cases hi : i = j <;> simp [siteStepDown_val, hi]
      have hneg := congrArg Neg.neg heig
      rw [← Finset.sum_neg_distrib] at hneg; dsimp only at hneg
      simp only [Nat.cast_sum] at hneg
      have hsum_eq : ∑ j : Fin n,
          ((-(N : ℝ) + ∑ i, (x i : ℝ)) *
              ((P x).eval (-(N : ℝ)) - (P (latticeStepUp x j)).eval (-(N : ℝ))) +
            if 0 < x j then (c j)⁻¹ * (x j : ℝ) *
              ((P x).eval (-(N : ℝ)) - (P (latticeStepDown x j)).eval (-(N : ℝ))) else 0) =
          (ascPochhammer ℝ M).eval (-(N : ℝ)) * ∑ j : Fin n,
            -((if h : ∑ i, x i < N then ((N : ℝ) - ∑ i, (x i : ℝ)) *
                (aomotoPolyFinite N u x m -
                  aomotoPolyFinite N u (siteStepUp ⟨x, hxN_le⟩ j h).val m) else 0) +
              if h : 0 < x j then -(c j)⁻¹ * (x j : ℝ) *
                (aomotoPolyFinite N u x m -
                  aomotoPolyFinite N u (siteStepDown ⟨x, hxN_le⟩ j h).val m) else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hP x _ hNne, hP (latticeStepUp x j) _ hNne, dite_eq_left hxN, hA_val, hA_up j]
        by_cases hxj : 0 < x j
        · rw [dite_eq_left hxj, hA_dn j hxj, hP (latticeStepDown x j) _ hNne]
          simp only [hxj, ite_true]; ring
        · rw [dite_eq_right hxj]; simp only [hxj, ite_false, add_zero]; ring
      change PLHS.eval (-(N : ℝ)) = PRHS.eval (-(N : ℝ))
      dsimp only [PRHS]
      rw [hPLHS_eval, hsum_eq, hneg, Polynomial.eval_mul, Polynomial.eval_C, hP x _ hNne,
        ← hA_val, meixnerEnergy_def]
      simp only [mul_neg, Finset.sum_neg_distrib]; ring
    refine (Set.infinite_range_of_injective fun k₁ k₂ h ↦ ?_).mono hsub
    exact_mod_cast add_right_cancel (by exact_mod_cast neg_inj.1 h : (k₁ : ℝ) + B = k₂ + B)
  have hβne : ∀ k ≤ M, (ascPochhammer ℝ k).eval β ≠ 0 :=
    fun k _ ↦ (ascPochhammer_pos k β hβ).ne'
  have hev := congrArg (fun p : Polynomial ℝ ↦ p.eval β) hpeq
  rw [hPLHS_eval] at hev
  have hL : (∑ j : Fin n, ((β + ∑ i, (x i : ℝ)) *
        ((P x).eval β - (P (latticeStepUp x j)).eval β) +
        if 0 < x j then (c j)⁻¹ * (x j : ℝ) * ((P x).eval β - (P (latticeStepDown x j)).eval β)
        else 0)) = (ascPochhammer ℝ M).eval β * ∑ j : Fin n,
        (meixnerBirth β x * (meixnerPoly β c hc hc_inj x m -
            meixnerPoly β c hc hc_inj (latticeStepUp x j) m) +
          if 0 < x j then meixnerDeath c j x * (meixnerPoly β c hc hc_inj x m -
            meixnerPoly β c hc hc_inj (latticeStepDown x j) m) else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hP x β hβne, hP (latticeStepUp x j) β hβne, meixnerBirth_def, meixnerDeath_def,
      meixnerPoly_def, meixnerPoly_def]
    by_cases hxj : 0 < x j
    · simp only [hxj, ite_true, hP (latticeStepDown x j) β hβne, meixnerPoly_def]; ring
    · simp only [hxj, ite_false, add_zero]; ring
  rw [hL] at hev
  simp only [PRHS, Polynomial.eval_mul, Polynomial.eval_C, hP x β hβne] at hev
  exact mul_left_cancel₀ (hβne M (le_refl M)) (by rw [hev, meixnerPoly_def]; ring)

theorem meixnerHam_mul_sqrt_poly_finset {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c)
    (x m : Fin n → ℕ) :
    ∑ y ∈ meixnerNeighbors x,
      meixnerHam β c x y * (Real.sqrt (meixnerWeight β c y) * meixnerPoly β c hc hc_inj y m) =
      meixnerEnergy hc hc_inj m *
        (Real.sqrt (meixnerWeight β c x) * meixnerPoly β c hc hc_inj x m) := by
  let f : (Fin n → ℕ) → ℝ :=
    fun y ↦ Real.sqrt (meixnerWeight β c y) * meixnerPoly β c hc hc_inj y m
  have hf_sum : ∑ y ∈ meixnerNeighbors x, meixnerHam β c x y * f y =
      ∑ j : Fin n, ((meixnerBirth β x + meixnerDeath c j x) * f x -
          Real.sqrt (meixnerBirth β x * meixnerDeath c j (latticeStepUp x j)) *
            f (latticeStepUp x j) -
          if 0 < x j then Real.sqrt (meixnerBirth β (latticeStepDown x j) * meixnerDeath c j x) *
            f (latticeStepDown x j) else 0) := by
    simp only [meixnerHam_def, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have h1 : (∑ y ∈ meixnerNeighbors x,
        (if x = y then meixnerBirth β x + meixnerDeath c j x else 0) * f y) =
        (meixnerBirth β x + meixnerDeath c j x) * f x := by
      rw [Finset.sum_eq_single_of_mem x (mem_meixnerNeighbors_self x)
        fun y _ hy ↦ by simp [hy.symm]]
      simp
    have h2 : (∑ y ∈ meixnerNeighbors x, (if latticeStepUp x j = y then
          Real.sqrt (meixnerBirth β x * meixnerDeath c j (latticeStepUp x j)) else 0) * f y) =
        Real.sqrt (meixnerBirth β x * meixnerDeath c j (latticeStepUp x j)) *
          f (latticeStepUp x j) := by
      rw [Finset.sum_eq_single_of_mem (latticeStepUp x j)
        (latticeStepUp_mem_meixnerNeighbors x j) fun y _ hy ↦ by simp [hy.symm]]
      simp
    have h3 : (∑ y ∈ meixnerNeighbors x, (if 0 < x j then if latticeStepDown x j = y then
          Real.sqrt (meixnerBirth β (latticeStepDown x j) * meixnerDeath c j x) else 0
        else 0) * f y) =
        if 0 < x j then Real.sqrt (meixnerBirth β (latticeStepDown x j) * meixnerDeath c j x) *
          f (latticeStepDown x j) else 0 := by
      by_cases hxj : 0 < x j
      · simp only [hxj, ite_true]
        rw [Finset.sum_eq_single_of_mem (latticeStepDown x j)
          (latticeStepDown_mem_meixnerNeighbors x j) fun y _ hy ↦ by simp [hy.symm]]
        simp
      · simp [hxj]
    rw [h1, h2, h3]
  have hB_nonneg : 0 ≤ meixnerBirth β x := by rw [meixnerBirth_def]; positivity
  have hup_sqrt : ∀ j,
      Real.sqrt (meixnerBirth β x * meixnerDeath c j (latticeStepUp x j)) *
        Real.sqrt (meixnerWeight β c (latticeStepUp x j)) =
        meixnerBirth β x * Real.sqrt (meixnerWeight β c x) := fun j ↦ by
    have hD : 0 ≤ meixnerDeath c j (latticeStepUp x j) := by
      rw [meixnerDeath_def]; exact mul_nonneg (inv_nonneg.2 (hc j).le) (Nat.cast_nonneg _)
    have hDj : meixnerDeath c j (latticeStepUp x j) = (c j)⁻¹ * ((x j : ℝ) + 1) := by
      rw [meixnerDeath_def, latticeStepUp_self]; push_cast; rfl
    have hci : c j ≠ 0 := (hc j).ne'
    have hbal : meixnerBirth β x * meixnerDeath c j (latticeStepUp x j) *
        meixnerWeight β c (latticeStepUp x j) = meixnerBirth β x ^ 2 * meixnerWeight β c x := by
      calc _ = meixnerBirth β x * (c j)⁻¹ *
              (meixnerWeight β c (latticeStepUp x j) * ((x j : ℝ) + 1)) := by rw [hDj]; ring
        _ = _ := by rw [meixnerWeight_latticeStepUp, meixnerBirth_def]; field_simp
    rw [← Real.sqrt_mul (mul_nonneg hB_nonneg hD), hbal, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hB_nonneg]
  have hdn_sqrt : ∀ j (hxj : 0 < x j),
      Real.sqrt (meixnerBirth β (latticeStepDown x j) * meixnerDeath c j x) *
        Real.sqrt (meixnerWeight β c (latticeStepDown x j)) =
        meixnerDeath c j x * Real.sqrt (meixnerWeight β c x) := fun j hxj ↦ by
    have hB' : 0 ≤ meixnerBirth β (latticeStepDown x j) := by rw [meixnerBirth_def]; positivity
    have hD : 0 ≤ meixnerDeath c j x := by
      rw [meixnerDeath_def]; exact mul_nonneg (inv_nonneg.2 (hc j).le) (Nat.cast_nonneg _)
    have hci : c j ≠ 0 := (hc j).ne'
    have hbal : meixnerBirth β (latticeStepDown x j) * meixnerDeath c j x *
        meixnerWeight β c (latticeStepDown x j) = meixnerDeath c j x ^ 2 * meixnerWeight β c x := by
      calc _ = meixnerDeath c j x * (c j)⁻¹ * (meixnerWeight β c (latticeStepDown x j) *
              ((β + ∑ i, (latticeStepDown x j i : ℝ)) * c j)) := by
            rw [meixnerBirth_def]; field_simp
        _ = _ := by rw [meixnerWeight_latticeStepDown β c x j hxj, meixnerDeath_def]; field_simp
    rw [← Real.sqrt_mul (mul_nonneg hB' hD), hbal, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hD]
  have hsum_eq : (∑ j : Fin n, ((meixnerBirth β x + meixnerDeath c j x) * f x -
          Real.sqrt (meixnerBirth β x * meixnerDeath c j (latticeStepUp x j)) *
            f (latticeStepUp x j) -
          if 0 < x j then Real.sqrt (meixnerBirth β (latticeStepDown x j) * meixnerDeath c j x) *
            f (latticeStepDown x j) else 0)) =
      Real.sqrt (meixnerWeight β c x) * ∑ j : Fin n,
        (meixnerBirth β x * (meixnerPoly β c hc hc_inj x m -
            meixnerPoly β c hc hc_inj (latticeStepUp x j) m) +
          if 0 < x j then meixnerDeath c j x * (meixnerPoly β c hc hc_inj x m -
            meixnerPoly β c hc hc_inj (latticeStepDown x j) m) else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f]
    have hu : Real.sqrt (meixnerBirth β x * meixnerDeath c j (latticeStepUp x j)) *
        (Real.sqrt (meixnerWeight β c (latticeStepUp x j)) *
          meixnerPoly β c hc hc_inj (latticeStepUp x j) m) =
        meixnerBirth β x * Real.sqrt (meixnerWeight β c x) *
          meixnerPoly β c hc hc_inj (latticeStepUp x j) m := by rw [← mul_assoc, hup_sqrt j]
    by_cases hxj : 0 < x j
    · have hd : Real.sqrt (meixnerBirth β (latticeStepDown x j) * meixnerDeath c j x) *
          (Real.sqrt (meixnerWeight β c (latticeStepDown x j)) *
            meixnerPoly β c hc hc_inj (latticeStepDown x j) m) =
          meixnerDeath c j x * Real.sqrt (meixnerWeight β c x) *
            meixnerPoly β c hc hc_inj (latticeStepDown x j) m := by
        rw [← mul_assoc, hdn_sqrt j hxj]
      simp only [hxj, ite_true, hu, hd]; ring
    · have hDz : meixnerDeath c j x = 0 := by simp [meixnerDeath_def, Nat.eq_zero_of_not_pos hxj]
      simp only [hxj, ite_false, hu, hDz]; ring
  rw [hf_sum, hsum_eq, aomotoPolyGeneral_meixner_eig hβ hc hc_inj x m]; ring

theorem hasSum_meixnerHam_mul_sqrt_poly {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c)
    (x m : Fin n → ℕ) :
    HasSum (fun y : Fin n → ℕ ↦
        meixnerHam β c x y * (Real.sqrt (meixnerWeight β c y) * meixnerPoly β c hc hc_inj y m))
      (meixnerEnergy hc hc_inj m *
        (Real.sqrt (meixnerWeight β c x) * meixnerPoly β c hc hc_inj x m)) := by
  rw [← meixnerHam_mul_sqrt_poly_finset hβ hc hc_inj x m]
  exact hasSum_sum_of_ne_finset_zero fun y hy ↦ by
    rw [meixnerHam_eq_zero_of_snd_not_mem_meixnerNeighbors β c hy, zero_mul]

theorem tsum_meixnerHam_mul_sqrt_poly {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c)
    (x m : Fin n → ℕ) :
    ∑' y : Fin n → ℕ,
      meixnerHam β c x y * (Real.sqrt (meixnerWeight β c y) * meixnerPoly β c hc hc_inj y m) =
      meixnerEnergy hc hc_inj m *
        (Real.sqrt (meixnerWeight β c x) * meixnerPoly β c hc hc_inj x m) :=
  (hasSum_meixnerHam_mul_sqrt_poly hβ hc hc_inj x m).tsum_eq

/-- Normalized orthonormal eigenfunctions
`φ_m(x) = √W(x, β, c) P_m(x; β, u) √W̄(m, β, c̄)`. -/
def meixnerPhi {n : ℕ} (β : ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (m x : Fin n → ℕ) : ℝ :=
  Real.sqrt (meixnerWeight β c x) * meixnerPoly β c hc hc_inj x m *
    Real.sqrt (meixnerDualWeight β (meixnerCBar c hc hc_inj) m)

theorem meixnerPhi_def {n : ℕ} (β : ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hc_inj : Function.Injective c) (m x : Fin n → ℕ) :
    meixnerPhi β c hc hc_inj m x =
      Real.sqrt (meixnerWeight β c x) * meixnerPoly β c hc hc_inj x m *
        Real.sqrt (meixnerDualWeight β (meixnerCBar c hc hc_inj) m) := (rfl)

theorem meixnerHam_phi_eig_finset {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c)
    (x m : Fin n → ℕ) :
    ∑ y ∈ meixnerNeighbors x, meixnerHam β c x y * meixnerPhi β c hc hc_inj m y =
      meixnerEnergy hc hc_inj m * meixnerPhi β c hc hc_inj m x := by
  have h := congrArg (fun z ↦ z * Real.sqrt (meixnerDualWeight β (meixnerCBar c hc hc_inj) m))
    (meixnerHam_mul_sqrt_poly_finset hβ hc hc_inj x m)
  rw [Finset.sum_mul] at h; simpa only [meixnerPhi_def, mul_assoc] using h

theorem hasSum_meixnerHam_phi_eig {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c)
    (x m : Fin n → ℕ) :
    HasSum (fun y : Fin n → ℕ ↦ meixnerHam β c x y * meixnerPhi β c hc hc_inj m y)
      (meixnerEnergy hc hc_inj m * meixnerPhi β c hc hc_inj m x) := by
  rw [← meixnerHam_phi_eig_finset hβ hc hc_inj x m]
  exact hasSum_sum_of_ne_finset_zero fun y hy ↦ by
    rw [meixnerHam_eq_zero_of_snd_not_mem_meixnerNeighbors β c hy, zero_mul]

theorem tsum_meixnerHam_phi_eig {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c)
    (x m : Fin n → ℕ) :
    ∑' y : Fin n → ℕ, meixnerHam β c x y * meixnerPhi β c hc hc_inj m y =
      meixnerEnergy hc hc_inj m * meixnerPhi β c hc hc_inj m x :=
  (hasSum_meixnerHam_phi_eig hβ hc hc_inj x m).tsum_eq

theorem meixnerPhi_orthonormal {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    (m m' : Fin n → ℕ) :
    HasSum (fun x : Fin n → ℕ ↦ meixnerPhi β c hc hc_inj m x * meixnerPhi β c hc hc_inj m' x)
      (if m = m' then 1 else 0) := by
  have horth := (meixnerPoly_orthogonality hβ hc hc_inj hc_sum m m').mul_left
    (Real.sqrt (meixnerDualWeight β (meixnerCBar c hc hc_inj) m) *
      Real.sqrt (meixnerDualWeight β (meixnerCBar c hc hc_inj) m'))
  have hRHS : Real.sqrt (meixnerDualWeight β (meixnerCBar c hc hc_inj) m) *
      Real.sqrt (meixnerDualWeight β (meixnerCBar c hc hc_inj) m') *
      (if m = m' then (meixnerDualWeight β (meixnerCBar c hc hc_inj) m)⁻¹ else 0) =
      if m = m' then 1 else 0 := by
    by_cases hmm' : m = m'
    · subst hmm'; have hw := meixnerDualWeight_pos hβ (meixnerCBar_pos hc hc_inj hc_sum) m
      simp [Real.mul_self_sqrt hw.le, mul_inv_cancel₀ hw.ne']
    · simp [hmm']
  rw [hRHS] at horth
  refine horth.congr_fun fun x ↦ ?_
  have hw := (meixnerWeight_pos hβ hc hc_sum x).le
  simp only [meixnerPhi_def]
  calc _ = (Real.sqrt (meixnerWeight β c x) * Real.sqrt (meixnerWeight β c x)) *
          (meixnerPoly β c hc hc_inj x m * meixnerPoly β c hc hc_inj x m' *
            Real.sqrt (meixnerDualWeight β (meixnerCBar c hc hc_inj) m) *
            Real.sqrt (meixnerDualWeight β (meixnerCBar c hc hc_inj) m')) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hw]; ring

theorem meixnerPhi_complete {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    (x y : Fin n → ℕ) :
    HasSum (fun m : Fin n → ℕ ↦ meixnerPhi β c hc hc_inj m x * meixnerPhi β c hc hc_inj m y)
      (if x = y then 1 else 0) := by
  let cBar := meixnerCBar c hc hc_inj
  have hcBar_pos := meixnerCBar_pos hc hc_inj hc_sum
  have hcBar_sum := sum_meixnerCBar_lt_one hc hc_inj hc_sum
  have hRow : ∀ i, ∑ j, cBar j * (meixnerU c hc hc_inj)ᵀ j i = ∑ j, cBar j - 1 := fun i ↦ by
    simpa only [Matrix.transpose_apply] using sum_meixnerCBar_mul_meixnerU hc hc_inj hc_sum i
  have hCol : ∀ i i', ∑ j, cBar j * (meixnerU c hc hc_inj)ᵀ j i * (meixnerU c hc hc_inj)ᵀ j i' =
      (∑ j, cBar j - 1) + if i = i' then (1 - ∑ k, cBar k) / c i else 0 := fun i i' ↦ by
    simpa only [Matrix.transpose_apply] using
      sum_meixnerCBar_mul_meixnerU_mul hc hc_inj hc_sum i i'
  have horth := (meixnerOrth_general hβ hcBar_pos hcBar_sum hc hc_sum
    (meixnerU c hc hc_inj)ᵀ hRow hCol x y).mul_left
    (Real.sqrt (meixnerWeight β c x) * Real.sqrt (meixnerWeight β c y) / (1 - ∑ j, cBar j) ^ β)
  have hRHS : (Real.sqrt (meixnerWeight β c x) * Real.sqrt (meixnerWeight β c y) /
        (1 - ∑ j, cBar j) ^ β) * (if x = y then (meixnerDualWeight β c x)⁻¹ else 0) =
      if x = y then 1 else 0 := by
    by_cases hxy : x = y
    · subst hxy
      have hwx := meixnerWeight_pos hβ hc hc_sum x
      have hdx := meixnerDualWeight_pos hβ hc x
      have hcBar_sum_eq : ∑ j, cBar j = ∑ i, c i := sum_meixnerCBar hc hc_inj hc_sum
      simp only [ite_true, Real.mul_self_sqrt hwx.le, hcBar_sum_eq]
      rw [← meixnerDualWeight_eq_meixnerWeight_div β c hc_sum x, mul_inv_cancel₀ hdx.ne']
    · simp [hxy]
  rw [hRHS] at horth
  refine horth.congr_fun fun m ↦ ?_
  have hcb_pos := Real.rpow_pos_of_pos (sub_pos.2 hcBar_sum) β
  simp only [meixnerPhi_def, meixnerPoly_def]
  rw [← aomotoPolyGeneral_swap β (meixnerU c hc hc_inj) x m,
    ← aomotoPolyGeneral_swap β (meixnerU c hc hc_inj) y m,
    meixnerDualWeight_eq_meixnerWeight_div β cBar hcBar_sum m]
  have hdm_nonneg : 0 ≤ meixnerWeight β cBar m / (1 - ∑ j, cBar j) ^ β :=
    div_nonneg (meixnerWeight_nonneg hβ (fun j ↦ (hcBar_pos j).le) hcBar_sum m) hcb_pos.le
  calc _ = Real.sqrt (meixnerWeight β c x) * Real.sqrt (meixnerWeight β c y) *
          (aomotoPolyGeneral β (meixnerU c hc hc_inj)ᵀ m x *
            aomotoPolyGeneral β (meixnerU c hc hc_inj)ᵀ m y) *
          (Real.sqrt (meixnerWeight β cBar m / (1 - ∑ j, cBar j) ^ β) *
            Real.sqrt (meixnerWeight β cBar m / (1 - ∑ j, cBar j) ^ β)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hdm_nonneg]; ring

end HamiltonianAndEigenfunctions

section AbsoluteSummability

private lemma one_add_sum_le_prod_one_add {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i, a i ≤ ∏ i, (1 + a i) := by
  have hgen : ∀ s : Finset (Fin n), 1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
    intro s; induction s using Finset.induction with
    | empty => simp
    | insert i s his ih =>
      rw [Finset.sum_insert his, Finset.prod_insert his]
      have ha_s : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg fun j _ ↦ ha j
      have := mul_le_mul_of_nonneg_left (a := 1 + a i) ih (by linarith [ha i])
      linarith [mul_nonneg (ha i) ha_s]
  exact hgen Finset.univ

private lemma summable_prod_of_summable {f : ℕ → ℝ} (hf_nonneg : ∀ k, 0 ≤ f k)
    (hf : Summable f) : ∀ n : ℕ, Summable fun x : Fin n → ℕ ↦ ∏ i, f (x i)
  | 0 => (hasSum_sum_of_ne_finset_zero (s := (Finset.univ : Finset (Fin 0 → ℕ)))
      fun b hb ↦ absurd (Finset.mem_univ b) hb).summable
  | n + 1 => by
    let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun x ↦ (x 0, Fin.tail x)
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun x ↦ Fin.cons_self_tail x }
    rw [← e.summable_iff]
    have hprod : (fun p : ℕ × (Fin n → ℕ) ↦
          ∏ i : Fin (n + 1), f ((Fin.cons p.1 p.2 : Fin (n + 1) → ℕ) i)) =
        fun p : ℕ × (Fin n → ℕ) ↦ f p.1 * ∏ j : Fin n, f (p.2 j) := by
      ext p; rw [Fin.prod_univ_succ]; simp
    simp only [Function.comp_def, e, Equiv.coe_fn_mk, hprod]
    exact Summable.mul_of_nonneg hf (summable_prod_of_summable hf_nonneg hf n)
      hf_nonneg fun y ↦ Finset.prod_nonneg fun j _ ↦ hf_nonneg (y j)

private lemma summable_geom_mul_one_add_pow {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (K : ℕ) :
    Summable fun k : ℕ ↦ ρ ^ k * (1 + (k : ℝ)) ^ K := by
  have hs0 : Summable fun k : ℕ ↦ ρ ^ k := summable_geometric_of_lt_one hρ0 hρ1
  have hsK : Summable fun k : ℕ ↦ (k : ℝ) ^ K * ρ ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one K
      (by simpa [Real.norm_eq_abs, abs_of_nonneg hρ0] using hρ1)
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    ((hs0.add hsK).mul_left ((2 : ℝ) ^ K))
  have hk_le : (1 + (k : ℝ)) ^ K ≤ (2 : ℝ) ^ K * (1 + (k : ℝ) ^ K) := by
    cases k with
    | zero =>
      simp
      nlinarith [one_le_pow₀ (n := K) (by norm_num : (1 : ℝ) ≤ 2),
        show (0 : ℝ) ≤ (0 : ℝ) ^ K by positivity]
    | succ m =>
      have hp : (1 + ((m + 1 : ℕ) : ℝ)) ^ K ≤ (2 * ((m + 1 : ℕ) : ℝ)) ^ K :=
        pow_le_pow_left₀ (by positivity) (by push_cast; linarith) K
      rw [mul_pow] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
  calc ρ ^ k * (1 + (k : ℝ)) ^ K ≤ ρ ^ k * ((2 : ℝ) ^ K * (1 + (k : ℝ) ^ K)) :=
        mul_le_mul_of_nonneg_left hk_le (pow_nonneg hρ0 k)
    _ = (2 : ℝ) ^ K * (ρ ^ k + (k : ℝ) ^ K * ρ ^ k) := by ring

theorem summable_sqrt_meixnerWeight_mul_one_add_sum_pow {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) (hd_sum : ∑ i, d i < 1) (K : ℕ) :
    Summable fun z : Fin n → ℕ ↦
      Real.sqrt (meixnerWeight β d z) * (1 + ∑ i, (z i : ℝ)) ^ K := by
  let ρ : ℝ := (1 + ∑ i, d i) / 2
  have hS_nonneg : 0 ≤ ∑ i, d i := Finset.sum_nonneg fun i _ ↦ (hd i).le
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  let d' : Fin n → ℝ := fun i ↦ d i / ρ
  have hd'_pos : ∀ i, 0 < d' i := fun i ↦ div_pos (hd i) hρ0
  have hd'_sum : ∑ i, d' i < 1 := by
    dsimp [d']; rw [← Finset.sum_div, div_lt_one hρ0]; dsimp [ρ]; linarith
  let C₀ : ℝ := ((1 - ∑ i, d i) / (1 - ∑ i, d' i)) ^ β
  have hC₀_pos := Real.rpow_pos_of_pos (div_pos (sub_pos.2 hd_sum) (sub_pos.2 hd'_sum)) β
  have hw_eq : ∀ z : Fin n → ℕ,
      meixnerWeight β d z = C₀ * meixnerWeight β d' z * ρ ^ (∑ i, z i) := fun z ↦ by
    rw [meixnerWeight_def, meixnerWeight_def]
    have hpow : (∏ i, d' i ^ z i) = (∏ i, d i ^ z i) / ρ ^ (∑ i, z i) := by
      simp only [d', div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    have hrpow : C₀ * (1 - ∑ i, d' i) ^ β = (1 - ∑ i, d i) ^ β := by
      dsimp [C₀]; rw [Real.div_rpow (sub_pos.2 hd_sum).le (sub_pos.2 hd'_sum).le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos (sub_pos.2 hd'_sum) β).ne']
    have := pow_ne_zero (∑ i, z i) hρ0.ne'
    rw [← hrpow, hpow]; field_simp
  have hDom1 := summable_meixnerWeight hβ (fun i ↦ (hd'_pos i).le) hd'_sum
  have hDom2 : Summable fun z : Fin n → ℕ ↦ ρ ^ (∑ i, z i) * (1 + ∑ i, (z i : ℝ)) ^ (2 * K) := by
    refine Summable.of_nonneg_of_le (fun z ↦ by positivity) (fun z ↦ ?_)
      (summable_prod_of_summable (fun k ↦ by positivity)
        (summable_geom_mul_one_add_pow hρ0.le hρ1 (2 * K)) n)
    have h1z := one_add_sum_le_prod_one_add (fun i ↦ (z i : ℝ)) (fun i ↦ Nat.cast_nonneg _)
    calc ρ ^ (∑ i, z i) * (1 + ∑ i, (z i : ℝ)) ^ (2 * K)
        ≤ ρ ^ (∑ i, z i) * (∏ i, (1 + (z i : ℝ))) ^ (2 * K) := by gcongr
      _ = ∏ i, (ρ ^ z i * (1 + (z i : ℝ)) ^ (2 * K)) := by
          rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Summable.of_nonneg_of_le (fun z ↦ by positivity) (fun z ↦ ?_)
    (((hDom1.add hDom2).div_const 2).mul_left (Real.sqrt C₀))
  have hw' := (meixnerWeight_pos hβ hd'_pos hd'_sum z).le
  have hsqrt : Real.sqrt (meixnerWeight β d z) =
      Real.sqrt C₀ * Real.sqrt (meixnerWeight β d' z) * Real.sqrt (ρ ^ (∑ i, z i)) := by
    rw [hw_eq z, Real.sqrt_mul (mul_nonneg hC₀_pos.le hw'), Real.sqrt_mul hC₀_pos.le]
  let a := Real.sqrt (meixnerWeight β d' z)
  let b := Real.sqrt (ρ ^ (∑ i, z i)) * (1 + ∑ i, (z i : ℝ)) ^ K
  have hb2 : b ^ 2 = ρ ^ (∑ i, z i) * (1 + ∑ i, (z i : ℝ)) ^ (2 * K) := by
    dsimp [b]; rw [mul_pow, Real.sq_sqrt (pow_nonneg hρ0.le _), ← pow_mul, mul_comm K 2]
  have ham :
      a * b ≤ (meixnerWeight β d' z + ρ ^ (∑ i, z i) * (1 + ∑ i, (z i : ℝ)) ^ (2 * K)) / 2 := by
    have := sq_nonneg (a - b); have := Real.sq_sqrt hw'; nlinarith
  rw [hsqrt]
  calc Real.sqrt C₀ * a * Real.sqrt (ρ ^ (∑ i, z i)) * (1 + ∑ i, (z i : ℝ)) ^ K
      = Real.sqrt C₀ * (a * b) := by dsimp [b]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ham (Real.sqrt_nonneg _)

private lemma abs_aomotoPolyGeneral_le {n : ℕ} {β : ℝ} (_hβ : 0 < β)
    (u : Matrix (Fin n) (Fin n) ℝ) (m : Fin n → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin n → ℕ,
      |aomotoPolyGeneral β u x m| ≤ C * (1 + ∑ i, (x i : ℝ)) ^ (∑ j, m j) := by
  let M : ℕ := ∑ j, m j
  let C : ℝ := ∑ c ∈ cMatFinset n M,
    |(∏ j, (ascPochhammer ℝ (∑ i, c i j)).eval (-(m j : ℝ))) /
        (ascPochhammer ℝ (∑ i, ∑ j, c i j)).eval β *
      ((∏ i, ∏ j, u i j ^ c i j) / (∏ i, ∏ j, ((c i j).factorial : ℝ)))|
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x ↦ ?_⟩
  rw [aomotoPolyGeneral_eq_sum_of_le (B := M) β u x m (min_le_right _ _)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun c hc ↦ ?_
  have hcM : ∑ i, ∑ j, c i j ≤ M := (mem_cMatFinset c).1 hc
  have h1x : (1 : ℝ) ≤ 1 + ∑ i, (x i : ℝ) := by
    have : 0 ≤ ∑ i, (x i : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  have hprod_le : |∏ i, (ascPochhammer ℝ (∑ j, c i j)).eval (-(x i : ℝ))| ≤
      (1 + ∑ i, (x i : ℝ)) ^ M := by
    calc |∏ i, (ascPochhammer ℝ (∑ j, c i j)).eval (-(x i : ℝ))|
        = ∏ i, ((x i).descFactorial (∑ j, c i j) : ℝ) := by
          rw [Finset.abs_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
            abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ ∏ i, (1 + ∑ l, (x l : ℝ)) ^ (∑ j, c i j) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
          have hd : ((x i).descFactorial (∑ j, c i j) : ℝ) ≤ (x i : ℝ) ^ (∑ j, c i j) := by
            exact_mod_cast Nat.descFactorial_le_pow (x i) (∑ j, c i j)
          have hx_le : (x i : ℝ) ≤ 1 + ∑ l, (x l : ℝ) := by
            have := Finset.single_le_sum (f := fun l ↦ (x l : ℝ))
              (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
            linarith
          exact hd.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hx_le _)
      _ = (1 + ∑ l, (x l : ℝ)) ^ (∑ i, ∑ j, c i j) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ (1 + ∑ l, (x l : ℝ)) ^ M := pow_le_pow_right₀ h1x hcM
  have hterm_eq : aomotoTerm u x m (fun k ↦ (ascPochhammer ℝ k).eval β) c =
      (∏ i, (ascPochhammer ℝ (∑ j, c i j)).eval (-(x i : ℝ))) *
        ((∏ j, (ascPochhammer ℝ (∑ i, c i j)).eval (-(m j : ℝ))) /
          (ascPochhammer ℝ (∑ i, ∑ j, c i j)).eval β *
          ((∏ i, ∏ j, u i j ^ c i j) / (∏ i, ∏ j, ((c i j).factorial : ℝ)))) := by
    rw [aomotoTerm_def]; ring
  calc |aomotoTerm u x m (fun k ↦ (ascPochhammer ℝ k).eval β) c|
      = |∏ i, (ascPochhammer ℝ (∑ j, c i j)).eval (-(x i : ℝ))| *
          |(∏ j, (ascPochhammer ℝ (∑ i, c i j)).eval (-(m j : ℝ))) /
            (ascPochhammer ℝ (∑ i, ∑ j, c i j)).eval β *
            ((∏ i, ∏ j, u i j ^ c i j) / (∏ i, ∏ j, ((c i j).factorial : ℝ)))| := by
        rw [hterm_eq, abs_mul]
    _ ≤ (1 + ∑ i, (x i : ℝ)) ^ M * _ := mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)
    _ = _ := mul_comm _ _

theorem summable_abs_one_add_sum_pow_mul_meixnerPhi_row {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    (m : Fin n → ℕ) (K : ℕ) :
    Summable fun x : Fin n → ℕ ↦ (1 + ∑ i, (x i : ℝ)) ^ K * |meixnerPhi β c hc hc_inj m x| := by
  obtain ⟨C, _, hbound⟩ := abs_aomotoPolyGeneral_le hβ (meixnerU c hc hc_inj) m
  let C' : ℝ := C * Real.sqrt (meixnerDualWeight β (meixnerCBar c hc hc_inj) m)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
    ((summable_sqrt_meixnerWeight_mul_one_add_sum_pow hβ hc hc_sum (K + ∑ j, m j)).mul_left C')
  simp only [meixnerPhi_def, meixnerPoly_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1x : 0 ≤ (1 + ∑ i, (x i : ℝ)) ^ K := by positivity
  calc _ ≤ (1 + ∑ i, (x i : ℝ)) ^ K *
          (Real.sqrt (meixnerWeight β c x) * (C * (1 + ∑ i, (x i : ℝ)) ^ (∑ j, m j)) *
            Real.sqrt (meixnerDualWeight β (meixnerCBar c hc hc_inj) m)) := by
        gcongr; exact hbound x
    _ = C' * (Real.sqrt (meixnerWeight β c x) * (1 + ∑ i, (x i : ℝ)) ^ (K + ∑ j, m j)) := by
        dsimp [C']; rw [pow_add]; ring

theorem summable_abs_meixnerPhi_row {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    (m : Fin n → ℕ) :
    Summable fun x : Fin n → ℕ ↦ |meixnerPhi β c hc hc_inj m x| := by
  simpa using summable_abs_one_add_sum_pow_mul_meixnerPhi_row hβ hc hc_inj hc_sum m 0

private lemma abs_meixnerPhi_col_bound {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    (x : Fin n → ℕ) :
    ∃ K : ℝ, ∀ m : Fin n → ℕ, |meixnerPhi β c hc hc_inj m x| ≤
      K * (Real.sqrt (meixnerWeight β (meixnerCBar c hc hc_inj) m) *
        (1 + ∑ j, (m j : ℝ)) ^ (∑ i, x i)) := by
  let cBar := meixnerCBar c hc hc_inj
  have hcBar_pos := meixnerCBar_pos hc hc_inj hc_sum
  have hcBar_sum := sum_meixnerCBar_lt_one hc hc_inj hc_sum
  obtain ⟨C, _, hbound⟩ := abs_aomotoPolyGeneral_le hβ (meixnerU c hc hc_inj)ᵀ x
  refine ⟨C * Real.sqrt (meixnerWeight β c x) / Real.sqrt ((1 - ∑ j, cBar j) ^ β), fun m ↦ ?_⟩
  have hP_le : |meixnerPoly β c hc hc_inj x m| ≤ C * (1 + ∑ j, (m j : ℝ)) ^ (∑ i, x i) := by
    rw [meixnerPoly_def, ← aomotoPolyGeneral_swap]; exact hbound m
  have hdw : Real.sqrt (meixnerDualWeight β cBar m) =
      Real.sqrt (meixnerWeight β cBar m) / Real.sqrt ((1 - ∑ j, cBar j) ^ β) := by
    rw [meixnerDualWeight_eq_meixnerWeight_div β cBar hcBar_sum m,
      Real.sqrt_div (meixnerWeight_nonneg hβ (fun j ↦ (hcBar_pos j).le) hcBar_sum m)]
  rw [meixnerPhi_def, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _), hdw]
  calc _ ≤ Real.sqrt (meixnerWeight β c x) * (C * (1 + ∑ j, (m j : ℝ)) ^ (∑ i, x i)) *
          (Real.sqrt (meixnerWeight β cBar m) / Real.sqrt ((1 - ∑ j, cBar j) ^ β)) := by gcongr
    _ = _ := by ring

theorem summable_abs_meixnerEnergy_mul_meixnerPhi_col {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    (x : Fin n → ℕ) :
    Summable fun m : Fin n → ℕ ↦
      |meixnerEnergy hc hc_inj m * meixnerPhi β c hc hc_inj m x| := by
  let cBar := meixnerCBar c hc hc_inj
  obtain ⟨K, hK⟩ := abs_meixnerPhi_col_bound hβ hc hc_inj hc_sum x
  let Λ : ℝ := ∑ j, meixnerLam hc hc_inj j
  have hΛ_nonneg : 0 ≤ Λ := Finset.sum_nonneg fun j _ ↦ (meixnerLam_pos hc hc_inj hc_sum j).le
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
    ((summable_sqrt_meixnerWeight_mul_one_add_sum_pow hβ (meixnerCBar_pos hc hc_inj hc_sum)
      (sum_meixnerCBar_lt_one hc hc_inj hc_sum) (∑ i, x i + 1)).mul_left (Λ * K))
  have hE_le : |meixnerEnergy hc hc_inj m| ≤ Λ * (1 + ∑ j, (m j : ℝ)) := by
    rw [abs_of_nonneg (meixnerEnergy_nonneg hc hc_inj hc_sum m), meixnerEnergy_def]
    calc ∑ j, (m j : ℝ) * meixnerLam hc hc_inj j ≤ ∑ j, (m j : ℝ) * Λ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun k _ ↦ (meixnerLam_pos hc hc_inj hc_sum k).le)
              (Finset.mem_univ j)) (Nat.cast_nonneg _)
      _ = (∑ j, (m j : ℝ)) * Λ := (Finset.sum_mul _ _ _).symm
      _ ≤ Λ * (1 + ∑ j, (m j : ℝ)) := by linarith [hΛ_nonneg]
  rw [abs_mul]
  calc |meixnerEnergy hc hc_inj m| * |meixnerPhi β c hc hc_inj m x|
      ≤ (Λ * (1 + ∑ j, (m j : ℝ))) *
          (K * (Real.sqrt (meixnerWeight β cBar m) * (1 + ∑ j, (m j : ℝ)) ^ (∑ i, x i))) :=
        mul_le_mul hE_le (hK m) (abs_nonneg _) (by positivity)
    _ = (Λ * K) * (Real.sqrt (meixnerWeight β cBar m) *
          (1 + ∑ j, (m j : ℝ)) ^ (∑ i, x i + 1)) := by rw [pow_succ']; ring

theorem summable_abs_meixnerPhi_col {n : ℕ} {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hc_inj : Function.Injective c) (hc_sum : ∑ i, c i < 1)
    (x : Fin n → ℕ) :
    Summable fun m : Fin n → ℕ ↦ |meixnerPhi β c hc hc_inj m x| := by
  obtain ⟨K, hK⟩ := abs_meixnerPhi_col_bound hβ hc hc_inj hc_sum x
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hK
    ((summable_sqrt_meixnerWeight_mul_one_add_sum_pow hβ (meixnerCBar_pos hc hc_inj hc_sum)
      (sum_meixnerCBar_lt_one hc hc_inj hc_sum) (∑ i, x i)).mul_left K)

/-- Non-vacuity witness showing the standing parameter assumptions are jointly satisfiable. -/
theorem meixnerStanding_witness :
    ∃ (n : ℕ) (β : ℝ) (c : Fin n → ℝ),
      2 ≤ n ∧ 0 < β ∧ (∀ i, 0 < c i) ∧ Function.Injective c ∧ ∑ i, c i < 1 := by
  refine ⟨2, 1, ![1 / 4, 1 / 3], le_refl 2, zero_lt_one, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · norm_num [Fin.sum_univ_two]

end AbsoluteSummability

end

end

end Papers.arxiv_2502_05455

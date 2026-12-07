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

public import Papers.arxiv_2502_05455.RahmanCommon
public import Papers.arxiv_2502_05455.AomotoGelfand
import Mathlib.Analysis.Real.Sqrt

/-!
# Symmetric Rahman Hamiltonians and Generating-Function Left Eigenvector Action

Formalizes the shared Hamiltonian and generating-function action lemmas for Type (1) and Type (2)
Rahman Markov chains from Section 4 of `arXiv:2502.05455v2`:
- Symmetric Hamiltonian `rahmanHamiltonian`, symmetry from reversibility, and lifting of left
  eigenvectors to orthonormal eigenfunctions `finiteOrthonormalPhi`,
- Generating-function kernel actions `rahmanKernel1_genPoly_sum` and `rahmanKernel2_genPoly_sum`,
- Sufficient conditions `rahmanKernel1_left_eig_of_gen` and `rahmanKernel2_left_eig_of_gen` for
  multiplicative eigenvalue equations on `aomotoPolyFinite`.

## Source correspondence

Formalizes Section 4 (`main.tex:638-659, 670-675, 720-725`) of `arXiv:2502.05455v2`.
-/

namespace Papers.arxiv_2502_05455

open scoped Matrix

public section

noncomputable section

/-- Reversible Hamiltonian matrix `H(x, y) = W(x)^{-1/2} K(x, y) W(y)^{1/2}`. -/
def rahmanHamiltonian {n N : ℕ} (K : Site n N → Site n N → ℝ) (η : Fin n → ℝ)
    (x y : Site n N) : ℝ :=
  (Real.sqrt (multinomialDist η x))⁻¹ * K x y * Real.sqrt (multinomialDist η y)

theorem rahmanHamiltonian_def {n N : ℕ} (K : Site n N → Site n N → ℝ) (η : Fin n → ℝ)
    (x y : Site n N) :
    rahmanHamiltonian K η x y =
      (Real.sqrt (multinomialDist η x))⁻¹ * K x y * Real.sqrt (multinomialDist η y) := by rfl

theorem rahmanHamiltonian_symm_of_reversible {n N : ℕ} {K : Site n N → Site n N → ℝ}
    {η : Fin n → ℝ} (hW : ∀ x : Site n N, 0 < multinomialDist η x)
    (hrev : ∀ x y : Site n N, K x y * multinomialDist η y = K y x * multinomialDist η x)
    (x y : Site n N) :
    rahmanHamiltonian K η x y = rahmanHamiltonian K η y x := by
  simp only [rahmanHamiltonian_def]
  have hx : 0 < Real.sqrt (multinomialDist η x) := Real.sqrt_pos.2 (hW x)
  have hy : 0 < Real.sqrt (multinomialDist η y) := Real.sqrt_pos.2 (hW y)
  have hsqx : Real.sqrt (multinomialDist η x) * Real.sqrt (multinomialDist η x) =
      multinomialDist η x := Real.mul_self_sqrt (hW x).le
  have hsqy : Real.sqrt (multinomialDist η y) * Real.sqrt (multinomialDist η y) =
      multinomialDist η y := Real.mul_self_sqrt (hW y).le
  have hden : Real.sqrt (multinomialDist η x) * Real.sqrt (multinomialDist η y) ≠ 0 :=
    mul_ne_zero hx.ne' hy.ne'
  have hL : (Real.sqrt (multinomialDist η x))⁻¹ * K x y * Real.sqrt (multinomialDist η y) =
      (K x y * multinomialDist η y) /
        (Real.sqrt (multinomialDist η x) * Real.sqrt (multinomialDist η y)) := by
    rw [eq_div_iff hden]
    calc
      (Real.sqrt (multinomialDist η x))⁻¹ * K x y * Real.sqrt (multinomialDist η y) *
          (Real.sqrt (multinomialDist η x) * Real.sqrt (multinomialDist η y))
        = ((Real.sqrt (multinomialDist η x))⁻¹ * Real.sqrt (multinomialDist η x)) *
            K x y * (Real.sqrt (multinomialDist η y) * Real.sqrt (multinomialDist η y)) := by
          ring
      _ = K x y * multinomialDist η y := by
          rw [inv_mul_cancel₀ hx.ne', one_mul, hsqy]
  have hR : (Real.sqrt (multinomialDist η y))⁻¹ * K y x * Real.sqrt (multinomialDist η x) =
      (K y x * multinomialDist η x) /
        (Real.sqrt (multinomialDist η x) * Real.sqrt (multinomialDist η y)) := by
    rw [eq_div_iff hden]
    calc
      (Real.sqrt (multinomialDist η y))⁻¹ * K y x * Real.sqrt (multinomialDist η x) *
          (Real.sqrt (multinomialDist η x) * Real.sqrt (multinomialDist η y))
        = ((Real.sqrt (multinomialDist η y))⁻¹ * Real.sqrt (multinomialDist η y)) *
            K y x * (Real.sqrt (multinomialDist η x) * Real.sqrt (multinomialDist η x)) := by
          ring
      _ = K y x * multinomialDist η x := by
          rw [inv_mul_cancel₀ hy.ne', one_mul, hsqx]
  rw [hL, hR, hrev x y]

theorem rahmanHamiltonian_eig_of_left_eig {n N : ℕ} {K : Site n N → Site n N → ℝ}
    {η pBar : Fin n → ℝ} {u : Matrix (Fin n) (Fin n) ℝ} {E : ℝ}
    (hW : ∀ x : Site n N, 0 < multinomialDist η x)
    (hrev : ∀ x y : Site n N, K x y * multinomialDist η y = K y x * multinomialDist η x)
    {x m : Site n N}
    (heig : ∑ y : Site n N, K y x * aomotoPolyFinite N u y.val m.val =
      E * aomotoPolyFinite N u x.val m.val) :
    ∑ y : Site n N, rahmanHamiltonian K η x y * finiteOrthonormalPhi η pBar u y m =
      E * finiteOrthonormalPhi η pBar u x m := by
  have hx : Real.sqrt (multinomialDist η x) ≠ 0 := (Real.sqrt_pos.2 (hW x)).ne'
  have hterm : ∀ y : Site n N,
      rahmanHamiltonian K η x y * finiteOrthonormalPhi η pBar u y m =
        Real.sqrt (multinomialDist η x) *
          (K y x * aomotoPolyFinite N u y.val m.val) *
          Real.sqrt (multiChooseWeight pBar m) := by
    intro y
    rw [rahmanHamiltonian_def, finiteOrthonormalPhi_def]
    have hsqy : Real.sqrt (multinomialDist η y) * Real.sqrt (multinomialDist η y) =
        multinomialDist η y := Real.mul_self_sqrt (hW y).le
    have hsqx : Real.sqrt (multinomialDist η x) * Real.sqrt (multinomialDist η x) =
        multinomialDist η x := Real.mul_self_sqrt (hW x).le
    calc
      ((Real.sqrt (multinomialDist η x))⁻¹ * K x y * Real.sqrt (multinomialDist η y)) *
          (Real.sqrt (multinomialDist η y) * aomotoPolyFinite N u y.val m.val *
            Real.sqrt (multiChooseWeight pBar m))
        = (Real.sqrt (multinomialDist η x))⁻¹ *
            (K x y * (Real.sqrt (multinomialDist η y) * Real.sqrt (multinomialDist η y))) *
            aomotoPolyFinite N u y.val m.val * Real.sqrt (multiChooseWeight pBar m) := by
          ring
      _ = (Real.sqrt (multinomialDist η x))⁻¹ * (K x y * multinomialDist η y) *
            aomotoPolyFinite N u y.val m.val * Real.sqrt (multiChooseWeight pBar m) := by
          rw [hsqy]
      _ = (Real.sqrt (multinomialDist η x))⁻¹ * (K y x * multinomialDist η x) *
            aomotoPolyFinite N u y.val m.val * Real.sqrt (multiChooseWeight pBar m) := by
          rw [hrev x y]
      _ = ((Real.sqrt (multinomialDist η x))⁻¹ * (Real.sqrt (multinomialDist η x) *
            Real.sqrt (multinomialDist η x))) *
            (K y x * aomotoPolyFinite N u y.val m.val) *
            Real.sqrt (multiChooseWeight pBar m) := by
          rw [hsqx]
          ring
      _ = Real.sqrt (multinomialDist η x) * (K y x * aomotoPolyFinite N u y.val m.val) *
            Real.sqrt (multiChooseWeight pBar m) := by
          rw [← mul_assoc ((Real.sqrt (multinomialDist η x))⁻¹), inv_mul_cancel₀ hx, one_mul]
  rw [Finset.sum_congr rfl fun y _ ↦ hterm y, ← Finset.sum_mul, ← Finset.mul_sum, heig,
    finiteOrthonormalPhi_def]
  ring

private lemma rahman_S1_eq {n : ℕ} (β : Fin n → ℝ) (u : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial.C (1 - ∑ i, β i) * (1 + ∑ j, MvPolynomial.X j) +
      ∑ i, MvPolynomial.C (β i) *
        (1 + ∑ j, MvPolynomial.C (1 - u i j) * MvPolynomial.X j) =
      1 + ∑ j, MvPolynomial.C (1 - ∑ i, β i * u i j) * MvPolynomial.X j := by
  simp only [mul_add, mul_one, Finset.mul_sum, Finset.sum_add_distrib]
  have hconst : MvPolynomial.C (1 - ∑ i, β i) + ∑ i, MvPolynomial.C (β i) =
      (1 : MvPolynomial (Fin n) ℝ) := by
    rw [← map_sum, ← map_add, sub_add_cancel, map_one]
  have hX :
      (∑ j, MvPolynomial.C (1 - ∑ i, β i) * MvPolynomial.X j) +
        (∑ i, ∑ j, MvPolynomial.C (β i) * (MvPolynomial.C (1 - u i j) * MvPolynomial.X j)) =
      ∑ j, MvPolynomial.C (1 - ∑ i, β i * u i j) * MvPolynomial.X j := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j ↦ MvPolynomial.C (β i) * (MvPolynomial.C (1 - u i j) * MvPolynomial.X j))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoeff : (1 - ∑ i, β i) + ∑ i, β i * (1 - u i j) = 1 - ∑ i, β i * u i j := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      ring
    have hsum :
        (∑ i, MvPolynomial.C (β i) * (MvPolynomial.C (1 - u i j) * MvPolynomial.X j)) =
          MvPolynomial.C (∑ i, β i * (1 - u i j)) * MvPolynomial.X j := by
      simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
    rw [hsum, ← add_mul, ← map_add, hcoeff]
  calc
    MvPolynomial.C (1 - ∑ i, β i) + ∑ j, MvPolynomial.C (1 - ∑ i, β i) * MvPolynomial.X j +
        ((∑ i, MvPolynomial.C (β i)) +
          ∑ i, ∑ j, MvPolynomial.C (β i) * (MvPolynomial.C (1 - u i j) * MvPolynomial.X j))
      = (MvPolynomial.C (1 - ∑ i, β i) + ∑ i, MvPolynomial.C (β i)) +
          ((∑ j, MvPolynomial.C (1 - ∑ i, β i) * MvPolynomial.X j) +
            ∑ i, ∑ j, MvPolynomial.C (β i) * (MvPolynomial.C (1 - u i j) * MvPolynomial.X j)) := by
        abel
    _ = 1 + ∑ j, MvPolynomial.C (1 - ∑ i, β i * u i j) * MvPolynomial.X j := by
        rw [hconst, hX]

private lemma sum_site_multinomial_genPoly {n M : ℕ} (β : Fin n → ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ) :
    (∑ w : Site n M, MvPolynomial.C (multinomialDist β w) * finiteGenPoly M u w) =
      (1 + ∑ j, MvPolynomial.C (1 - ∑ i, β i * u i j) * MvPolynomial.X j) ^ M := by
  let T₀ : MvPolynomial (Fin n) ℝ := 1 + ∑ j, MvPolynomial.X j
  let T : Fin n → MvPolynomial (Fin n) ℝ :=
    fun i ↦ 1 + ∑ j, MvPolynomial.C (1 - u i j) * MvPolynomial.X j
  have hLHS :
      (∑ w : Site n M, MvPolynomial.C (multinomialDist β w) * finiteGenPoly M u w) =
      ∑ w : Site n M,
        (siteMultiChoose w : MvPolynomial (Fin n) ℝ) *
          (MvPolynomial.C (1 - ∑ i, β i) * T₀) ^ (M - ∑ i, w.val i) *
          ∏ i, (MvPolynomial.C (β i) * T i) ^ w.val i := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [multinomialDist_def, finiteGenPoly_def, map_mul, map_pow, map_prod,
      map_natCast, mul_pow, Finset.prod_mul_distrib, T₀, T]
    ring
  rw [hLHS, sum_site_multinomial_mul_prod]
  exact congrArg (· ^ M) (rahman_S1_eq β u)

private lemma sum_site_prod_binomial_poly {n N : ℕ} (y : Site n N)
    (α : Fin n → ℝ) (A B : Fin n → MvPolynomial (Fin n) ℝ) :
    (∑ z : Site n N,
      if ∀ i, z.val i ≤ y.val i then
        ∏ i, MvPolynomial.C ((y.val i).choose (z.val i) : ℝ) *
          (MvPolynomial.C (α i) * A i) ^ z.val i *
          (MvPolynomial.C (1 - α i) * B i) ^ (y.val i - z.val i)
      else 0) =
      ∏ i, (MvPolynomial.C (α i) * A i + MvPolynomial.C (1 - α i) * B i) ^ y.val i := by
  classical
  let s : Finset (Fin n → ℕ) := Fintype.piFinset fun i ↦ Finset.range (y.val i + 1)
  have hsplit : ∀ z : Site n N,
      (if ∀ i, z.val i ≤ y.val i then
        ∏ i, MvPolynomial.C ((y.val i).choose (z.val i) : ℝ) *
          (MvPolynomial.C (α i) * A i) ^ z.val i *
          (MvPolynomial.C (1 - α i) * B i) ^ (y.val i - z.val i)
      else 0) =
      if _ : ∀ i, z.val i ≤ y.val i then
        ∏ i, MvPolynomial.C ((y.val i).choose (z.val i) : ℝ) *
          (MvPolynomial.C (α i) * A i) ^ z.val i *
          (MvPolynomial.C (1 - α i) * B i) ^ (y.val i - z.val i)
      else 0 := fun _ ↦ rfl
  simp_rw [hsplit]
  have hbij :
      (∑ z : Site n N,
        if _ : ∀ i, z.val i ≤ y.val i then
          ∏ i, MvPolynomial.C ((y.val i).choose (z.val i) : ℝ) *
            (MvPolynomial.C (α i) * A i) ^ z.val i *
            (MvPolynomial.C (1 - α i) * B i) ^ (y.val i - z.val i)
        else 0) =
      ∑ g ∈ s,
        ∏ i, MvPolynomial.C ((y.val i).choose (g i) : ℝ) *
          (MvPolynomial.C (α i) * A i) ^ g i *
          (MvPolynomial.C (1 - α i) * B i) ^ (y.val i - g i) := by
    refine rahman_sum_dite_bij Finset.univ (fun z : Site n N ↦ ∀ i, z.val i ≤ y.val i)
      (fun z _ ↦ ∏ i, MvPolynomial.C ((y.val i).choose (z.val i) : ℝ) *
        (MvPolynomial.C (α i) * A i) ^ z.val i *
        (MvPolynomial.C (1 - α i) * B i) ^ (y.val i - z.val i))
      s
      (fun g ↦ ∏ i, MvPolynomial.C ((y.val i).choose (g i) : ℝ) *
        (MvPolynomial.C (α i) * A i) ^ g i *
        (MvPolynomial.C (1 - α i) * B i) ^ (y.val i - g i))
      (fun g hg ↦ ⟨g, (Finset.sum_le_sum fun i _ ↦
        Nat.lt_succ_iff.1 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 hg) i))).trans y.sum_le⟩)
      (fun g hg ↦ ⟨Finset.mem_univ _, fun i ↦
        Nat.lt_succ_iff.1 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 hg) i))⟩)
      (fun _ _ _ _ h ↦ congrArg Site.val h)
      (fun z _ hz ↦ ⟨z.val, Fintype.mem_piFinset.2 fun i ↦
        Finset.mem_range.2 (Nat.lt_succ_of_le (hz i)), Site.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij]
  dsimp only [s]
  rw [← rahman_prod_sum_piFinset (s := fun i ↦ Finset.range (y.val i + 1))
    (f := fun i k ↦ MvPolynomial.C ((y.val i).choose k : ℝ) *
      (MvPolynomial.C (α i) * A i) ^ k *
      (MvPolynomial.C (1 - α i) * B i) ^ (y.val i - k))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [add_pow (MvPolynomial.C (α i) * A i) (MvPolynomial.C (1 - α i) * B i) (y.val i)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← map_natCast (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n) ℝ)]
  ring

private lemma C_dite_mul {n : ℕ} {P : Prop} [Decidable P] (f : P → ℝ)
    (q : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.C (if h : P then f h else 0) * q =
      if h : P then MvPolynomial.C (f h) * q else 0 := by
  by_cases h : P
  · rw [dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h, map_zero, zero_mul]

private lemma sum_ite_const_mul {α R : Type*} [NonUnitalNonAssocSemiring R] (s : Finset α)
    (P : α → Prop) [DecidablePred P] (c : R) (f : α → R) :
    (∑ z ∈ s, if P z then c * f z else 0) = c * ∑ z ∈ s, if P z then f z else 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs <;> simp

theorem rahmanKernel1_genPoly_sum {n N : ℕ} (α β : Fin n → ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ) (y : Site n N) :
    (∑ x : Site n N, rahmanKernel1 α β x y • finiteGenPoly N u x) =
      (1 + ∑ j, MvPolynomial.C (1 - ∑ i, β i * u i j) * MvPolynomial.X j) ^
          (N - ∑ i, y.val i) *
        ∏ i, (MvPolynomial.C (α i) *
            (1 + ∑ j, MvPolynomial.C (1 - u i j) * MvPolynomial.X j) +
          MvPolynomial.C (1 - α i) *
            (1 + ∑ j, MvPolynomial.C (1 - ∑ k, β k * u k j) * MvPolynomial.X j)) ^ y.val i := by
  classical
  let T : Fin n → MvPolynomial (Fin n) ℝ :=
    fun i ↦ 1 + ∑ j, MvPolynomial.C (1 - u i j) * MvPolynomial.X j
  let S₁ : MvPolynomial (Fin n) ℝ :=
    1 + ∑ j, MvPolynomial.C (1 - ∑ i, β i * u i j) * MvPolynomial.X j
  simp_rw [MvPolynomial.smul_eq_C_mul, rahmanKernel1_def, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ z : Site n N,
      (∑ x : Site n N,
        MvPolynomial.C (if h : (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i) then
          multinomialDist (N := N - ∑ i, z.val i) β
            ⟨fun i ↦ x.val i - z.val i, rahmanSiteSub_sum_le x z h.1⟩ *
            ∏ i, binomialDist (z.val i) (y.val i) (α i)
        else 0) * finiteGenPoly N u x) =
      if ∀ i, z.val i ≤ y.val i then
        S₁ ^ (N - ∑ i, y.val i) *
          ∏ i, MvPolynomial.C ((y.val i).choose (z.val i) : ℝ) *
            (MvPolynomial.C (α i) * T i) ^ z.val i *
            (MvPolynomial.C (1 - α i) * S₁) ^ (y.val i - z.val i)
      else 0 := by
    intro z
    by_cases hy : ∀ i, z.val i ≤ y.val i
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hy hn]
      simp_rw [C_dite_mul]
      have hbij :
          (∑ x : Site n N,
            if h : (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i) then
              MvPolynomial.C (multinomialDist (N := N - ∑ i, z.val i) β
                ⟨fun i ↦ x.val i - z.val i, rahmanSiteSub_sum_le x z h.1⟩ *
                ∏ i, binomialDist (z.val i) (y.val i) (α i)) * finiteGenPoly N u x
            else 0) =
          (∑ w : Site n (N - ∑ i, z.val i),
            MvPolynomial.C (multinomialDist β w) * finiteGenPoly (N - ∑ i, z.val i) u w) *
            ∏ i, MvPolynomial.C (binomialDist (z.val i) (y.val i) (α i)) * T i ^ z.val i := by
        rw [Finset.sum_mul]
        refine rahman_sum_dite_bij Finset.univ
          (fun x : Site n N ↦ (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i))
          (fun x h ↦ MvPolynomial.C (multinomialDist (N := N - ∑ i, z.val i) β
            ⟨fun i ↦ x.val i - z.val i, rahmanSiteSub_sum_le x z h.1⟩ *
            ∏ i, binomialDist (z.val i) (y.val i) (α i)) * finiteGenPoly N u x)
          Finset.univ
          (fun w ↦ (MvPolynomial.C (multinomialDist β w) * finiteGenPoly (N - ∑ i, z.val i) u w) *
            ∏ i, MvPolynomial.C (binomialDist (z.val i) (y.val i) (α i)) * T i ^ z.val i)
          (fun w _ ↦ ⟨fun i ↦ w.val i + z.val i, by
            rw [Finset.sum_add_distrib]
            have hw := w.sum_le
            have hz := z.sum_le
            omega⟩)
          (fun w _ ↦ ⟨Finset.mem_univ _, fun i ↦ Nat.le_add_left _ _, hy⟩)
          (fun w₁ _ w₂ _ h ↦ by
            ext i
            have hi := congrFun (congrArg Site.val h) i
            dsimp at hi
            omega)
          (fun x _ hx ↦ ⟨⟨fun i ↦ x.val i - z.val i, rahmanSiteSub_sum_le x z hx.1⟩,
            Finset.mem_univ _, by
            ext i
            exact Nat.sub_add_cancel (hx.1 i)⟩)
          (fun w _ ↦ by
            have hsub : N - ∑ i, (w.val i + z.val i) = (N - ∑ i, z.val i) - ∑ i, w.val i := by
              rw [Finset.sum_add_distrib]
              have hw := w.sum_le
              have hz := z.sum_le
              omega
            have hwz : (⟨fun i ↦ (w.val i + z.val i) - z.val i, by
                simpa [Nat.add_sub_cancel] using w.sum_le⟩ : Site n (N - ∑ i, z.val i)) = w := by
              ext i
              exact Nat.add_sub_cancel _ _
            rw [hwz, map_mul, map_prod, finiteGenPoly_def, finiteGenPoly_def, hsub]
            simp only [pow_add, Finset.prod_mul_distrib]
            change MvPolynomial.C (multinomialDist β w) *
                (∏ i, MvPolynomial.C (binomialDist (z.val i) (y.val i) (α i))) *
                ((1 + ∑ j, MvPolynomial.X j) ^ ((N - ∑ i, z.val i) - ∑ i, w.val i) *
                  ((∏ i, T i ^ w.val i) * (∏ i, T i ^ z.val i))) =
              MvPolynomial.C (multinomialDist β w) *
                ((1 + ∑ j, MvPolynomial.X j) ^ ((N - ∑ i, z.val i) - ∑ i, w.val i) *
                  ∏ i, T i ^ w.val i) *
                ((∏ i, MvPolynomial.C (binomialDist (z.val i) (y.val i) (α i))) *
                  ∏ i, T i ^ z.val i)
            ring)
      rw [hbij, sum_site_multinomial_genPoly]
      have hN : N - ∑ i, z.val i = (N - ∑ i, y.val i) + ∑ i, (y.val i - z.val i) := by
        rw [Finset.sum_tsub_distrib _ fun i _ ↦ hy i]
        have hzy : ∑ i, z.val i ≤ ∑ i, y.val i := Finset.sum_le_sum fun i _ ↦ hy i
        have hys := y.sum_le
        omega
      change S₁ ^ (N - ∑ i, z.val i) *
          ∏ i, MvPolynomial.C (binomialDist (z.val i) (y.val i) (α i)) * T i ^ z.val i = _
      rw [hN, pow_add, ← Finset.prod_pow_eq_pow_sum, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [binomialDist_def, map_mul, map_mul, map_pow, map_pow, mul_pow, mul_pow]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hfalse : ¬ ((∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i)) := fun h ↦ hy h.2
      rw [dite_eq_right hfalse, map_zero, zero_mul]
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z, sum_ite_const_mul, sum_site_prod_binomial_poly]

theorem rahmanKernel2_genPoly_sum {n N : ℕ} (α β : Fin n → ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ) (y : Site n N) :
    (∑ x : Site n N, rahmanKernel2 α β x y • finiteGenPoly N u x) =
      (1 + ∑ j, MvPolynomial.C (1 - ∑ i, β i * u i j) * MvPolynomial.X j) ^
          (N - ∑ i, y.val i) *
        ∏ i, (MvPolynomial.C (α i) *
            (1 + ∑ j, MvPolynomial.C (1 - u i j) * MvPolynomial.X j) +
          MvPolynomial.C (1 - α i) * (1 + ∑ j, MvPolynomial.X j)) ^ y.val i := by
  classical
  let T₀ : MvPolynomial (Fin n) ℝ := 1 + ∑ j, MvPolynomial.X j
  let T : Fin n → MvPolynomial (Fin n) ℝ :=
    fun i ↦ 1 + ∑ j, MvPolynomial.C (1 - u i j) * MvPolynomial.X j
  let S₁ : MvPolynomial (Fin n) ℝ :=
    1 + ∑ j, MvPolynomial.C (1 - ∑ i, β i * u i j) * MvPolynomial.X j
  simp_rw [MvPolynomial.smul_eq_C_mul, rahmanKernel2_def, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ z : Site n N,
      (∑ x : Site n N,
        MvPolynomial.C (if h : (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i) ∧
            ∑ i, (x.val i - z.val i) ≤ N - ∑ i, y.val i then
          multinomialDist (N := N - ∑ i, y.val i) β ⟨fun i ↦ x.val i - z.val i, h.2.2⟩ *
            ∏ i, binomialDist (z.val i) (y.val i) (α i)
        else 0) * finiteGenPoly N u x) =
      if ∀ i, z.val i ≤ y.val i then
        S₁ ^ (N - ∑ i, y.val i) *
          ∏ i, MvPolynomial.C ((y.val i).choose (z.val i) : ℝ) *
            (MvPolynomial.C (α i) * T i) ^ z.val i *
            (MvPolynomial.C (1 - α i) * T₀) ^ (y.val i - z.val i)
      else 0 := by
    intro z
    by_cases hy : ∀ i, z.val i ≤ y.val i
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hy hn]
      simp_rw [C_dite_mul]
      have hbij :
          (∑ x : Site n N,
            if h : (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i) ∧
                ∑ i, (x.val i - z.val i) ≤ N - ∑ i, y.val i then
              MvPolynomial.C (multinomialDist (N := N - ∑ i, y.val i) β
                ⟨fun i ↦ x.val i - z.val i, h.2.2⟩ *
                ∏ i, binomialDist (z.val i) (y.val i) (α i)) * finiteGenPoly N u x
            else 0) =
          (∑ w : Site n (N - ∑ i, y.val i),
            MvPolynomial.C (multinomialDist β w) * finiteGenPoly (N - ∑ i, y.val i) u w) *
            (T₀ ^ (∑ i, (y.val i - z.val i)) *
              ∏ i, MvPolynomial.C (binomialDist (z.val i) (y.val i) (α i)) * T i ^ z.val i) := by
        rw [Finset.sum_mul]
        refine rahman_sum_dite_bij Finset.univ
          (fun x : Site n N ↦ (∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i) ∧
            ∑ i, (x.val i - z.val i) ≤ N - ∑ i, y.val i)
          (fun x h ↦ MvPolynomial.C (multinomialDist (N := N - ∑ i, y.val i) β
            ⟨fun i ↦ x.val i - z.val i, h.2.2⟩ *
            ∏ i, binomialDist (z.val i) (y.val i) (α i)) * finiteGenPoly N u x)
          Finset.univ
          (fun w ↦ (MvPolynomial.C (multinomialDist β w) *
              finiteGenPoly (N - ∑ i, y.val i) u w) *
            (T₀ ^ (∑ i, (y.val i - z.val i)) *
              ∏ i, MvPolynomial.C (binomialDist (z.val i) (y.val i) (α i)) * T i ^ z.val i))
          (fun w _ ↦ ⟨fun i ↦ w.val i + z.val i, by
            rw [Finset.sum_add_distrib]
            have hw := w.sum_le
            have hzy : ∑ i, z.val i ≤ ∑ i, y.val i := Finset.sum_le_sum fun i _ ↦ hy i
            have hys := y.sum_le
            omega⟩)
          (fun w _ ↦ ⟨Finset.mem_univ _, fun i ↦ Nat.le_add_left _ _, hy, by
            simpa [Nat.add_sub_cancel] using w.sum_le⟩)
          (fun w₁ _ w₂ _ h ↦ by
            ext i
            have hi := congrFun (congrArg Site.val h) i
            dsimp at hi
            omega)
          (fun x _ hx ↦ ⟨⟨fun i ↦ x.val i - z.val i, hx.2.2⟩, Finset.mem_univ _, by
            ext i
            exact Nat.sub_add_cancel (hx.1 i)⟩)
          (fun w _ ↦ by
            have hsub : N - ∑ i, (w.val i + z.val i) =
                ((N - ∑ i, y.val i) - ∑ i, w.val i) + ∑ i, (y.val i - z.val i) := by
              rw [Finset.sum_add_distrib, Finset.sum_tsub_distrib _ fun i _ ↦ hy i]
              have hw := w.sum_le
              have hzy : ∑ i, z.val i ≤ ∑ i, y.val i := Finset.sum_le_sum fun i _ ↦ hy i
              have hys := y.sum_le
              omega
            have hwy : (⟨fun i ↦ (w.val i + z.val i) - z.val i, by
                simpa [Nat.add_sub_cancel] using w.sum_le⟩ : Site n (N - ∑ i, y.val i)) = w := by
              ext i
              exact Nat.add_sub_cancel _ _
            rw [hwy, map_mul, map_prod, finiteGenPoly_def, finiteGenPoly_def, hsub]
            simp only [pow_add, Finset.prod_mul_distrib]
            change MvPolynomial.C (multinomialDist β w) *
                (∏ i, MvPolynomial.C (binomialDist (z.val i) (y.val i) (α i))) *
                ((T₀ ^ ((N - ∑ i, y.val i) - ∑ i, w.val i) * T₀ ^ (∑ i, (y.val i - z.val i))) *
                  ((∏ i, T i ^ w.val i) * (∏ i, T i ^ z.val i))) =
              MvPolynomial.C (multinomialDist β w) *
                (T₀ ^ ((N - ∑ i, y.val i) - ∑ i, w.val i) * ∏ i, T i ^ w.val i) *
                (T₀ ^ (∑ i, (y.val i - z.val i)) *
                  ((∏ i, MvPolynomial.C (binomialDist (z.val i) (y.val i) (α i))) *
                    ∏ i, T i ^ z.val i))
            ring)
      rw [hbij, sum_site_multinomial_genPoly]
      change S₁ ^ (N - ∑ i, y.val i) * (T₀ ^ (∑ i, (y.val i - z.val i)) *
          ∏ i, MvPolynomial.C (binomialDist (z.val i) (y.val i) (α i)) * T i ^ z.val i) = _
      rw [← Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [binomialDist_def, map_mul, map_mul, map_pow, map_pow, mul_pow, mul_pow]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hfalse : ¬ ((∀ i, z.val i ≤ x.val i) ∧ (∀ i, z.val i ≤ y.val i) ∧
          ∑ i, (x.val i - z.val i) ≤ N - ∑ i, y.val i) := fun h ↦ hy h.2.1
      rw [dite_eq_right hfalse, map_zero, zero_mul]
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z, sum_ite_const_mul, sum_site_prod_binomial_poly]

private lemma genPoly_lin_comb_eq {n : ℕ} (a : ℝ) (r c lam : Fin n → ℝ)
    (h : ∀ j, a * (1 - r j) + (1 - a) * c j = (1 - r j) * lam j) :
    MvPolynomial.C a * (1 + ∑ j, MvPolynomial.C (1 - r j) * MvPolynomial.X j) +
      MvPolynomial.C (1 - a) * (1 + ∑ j, MvPolynomial.C (c j) * MvPolynomial.X j) =
    1 + ∑ j, MvPolynomial.C (1 - r j) * (MvPolynomial.C (lam j) * MvPolynomial.X j) := by
  simp only [mul_add, mul_one, Finset.mul_sum]
  have hc : MvPolynomial.C a + MvPolynomial.C (1 - a) = (1 : MvPolynomial (Fin n) ℝ) := by
    rw [← map_add, add_sub_cancel, map_one]
  have hx :
      (∑ j, MvPolynomial.C a * (MvPolynomial.C (1 - r j) * MvPolynomial.X j)) +
        (∑ j, MvPolynomial.C (1 - a) * (MvPolynomial.C (c j) * MvPolynomial.X j)) =
      ∑ j, MvPolynomial.C (1 - r j) * (MvPolynomial.C (lam j) * MvPolynomial.X j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [← mul_assoc, ← map_mul, ← add_mul, ← map_add, h j]
  calc
    MvPolynomial.C a +
        ∑ j, MvPolynomial.C a * (MvPolynomial.C (1 - r j) * MvPolynomial.X j) +
        (MvPolynomial.C (1 - a) +
          ∑ j, MvPolynomial.C (1 - a) * (MvPolynomial.C (c j) * MvPolynomial.X j))
      = (MvPolynomial.C a + MvPolynomial.C (1 - a)) +
          ((∑ j, MvPolynomial.C a * (MvPolynomial.C (1 - r j) * MvPolynomial.X j)) +
            ∑ j, MvPolynomial.C (1 - a) * (MvPolynomial.C (c j) * MvPolynomial.X j)) := by
        abel
    _ = 1 + ∑ j, MvPolynomial.C (1 - r j) * (MvPolynomial.C (lam j) * MvPolynomial.X j) := by
        rw [hc, hx]

theorem rahmanKernel1_left_eig_of_gen {n N : ℕ} {α β lam : Fin n → ℝ}
    {u : Matrix (Fin n) (Fin n) ℝ}
    (hRow : ∀ j, ∑ i, β i * u i j = 1 - lam j)
    (hAlg : ∀ i j, α i * u i j + (1 - α i) * (1 - lam j) = 1 - lam j * (1 - u i j))
    (y m : Site n N) :
    ∑ x : Site n N, rahmanKernel1 α β x y * aomotoPolyFinite N u x.val m.val =
      (∏ j, lam j ^ m.val j) * aomotoPolyFinite N u y.val m.val := by
  refine aomotoPolyFinite_mul_genAction u lam (rahmanKernel1 α β) y ?_ m
  rw [rahmanKernel1_genPoly_sum]
  have hS1 :
      (1 + ∑ j, MvPolynomial.C (1 - ∑ i, β i * u i j) * MvPolynomial.X j) =
        1 + ∑ j, MvPolynomial.C (lam j) * MvPolynomial.X j := by
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hRow j, sub_sub_cancel]
  have hTi : ∀ i,
      MvPolynomial.C (α i) * (1 + ∑ j, MvPolynomial.C (1 - u i j) * MvPolynomial.X j) +
        MvPolynomial.C (1 - α i) * (1 + ∑ j, MvPolynomial.C (lam j) * MvPolynomial.X j) =
      1 + ∑ j, MvPolynomial.C (1 - u i j) * (MvPolynomial.C (lam j) * MvPolynomial.X j) :=
    fun i ↦ genPoly_lin_comb_eq (α i) (fun j ↦ u i j) lam lam fun j ↦ by linarith [hAlg i j]
  rw [hS1]
  have hprod :
      (∏ i, (MvPolynomial.C (α i) *
          (1 + ∑ j, MvPolynomial.C (1 - u i j) * MvPolynomial.X j) +
        MvPolynomial.C (1 - α i) * (1 + ∑ j, MvPolynomial.C (lam j) * MvPolynomial.X j)) ^
        y.val i) =
      ∏ i, (1 + ∑ j, MvPolynomial.C (1 - u i j) *
        (MvPolynomial.C (lam j) * MvPolynomial.X j)) ^ y.val i :=
    Finset.prod_congr rfl fun i _ ↦ congrArg (· ^ y.val i) (hTi i)
  rw [hprod]
  simp only [finiteGenPoly_def, map_mul, map_pow, map_prod, map_add, map_one, map_sum,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

theorem rahmanKernel2_left_eig_of_gen {n N : ℕ} {α β lam : Fin n → ℝ}
    {u : Matrix (Fin n) (Fin n) ℝ}
    (hRow : ∀ j, ∑ i, β i * u i j = 1 - lam j)
    (hAlg : ∀ i j, α i * u i j = 1 - lam j * (1 - u i j))
    (y m : Site n N) :
    ∑ x : Site n N, rahmanKernel2 α β x y * aomotoPolyFinite N u x.val m.val =
      (∏ j, lam j ^ m.val j) * aomotoPolyFinite N u y.val m.val := by
  refine aomotoPolyFinite_mul_genAction u lam (rahmanKernel2 α β) y ?_ m
  rw [rahmanKernel2_genPoly_sum]
  have hS1 :
      (1 + ∑ j, MvPolynomial.C (1 - ∑ i, β i * u i j) * MvPolynomial.X j) =
        1 + ∑ j, MvPolynomial.C (lam j) * MvPolynomial.X j := by
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hRow j, sub_sub_cancel]
  have hTi : ∀ i,
      MvPolynomial.C (α i) * (1 + ∑ j, MvPolynomial.C (1 - u i j) * MvPolynomial.X j) +
        MvPolynomial.C (1 - α i) * (1 + ∑ j, MvPolynomial.X j) =
      1 + ∑ j, MvPolynomial.C (1 - u i j) * (MvPolynomial.C (lam j) * MvPolynomial.X j) := by
    intro i
    have h1 : (1 + ∑ j, MvPolynomial.X j : MvPolynomial (Fin n) ℝ) =
        1 + ∑ j, MvPolynomial.C (1 : ℝ) * MvPolynomial.X j := by
      simp only [map_one, one_mul]
    rw [h1]
    exact genPoly_lin_comb_eq (α i) (fun j ↦ u i j) (fun _ ↦ 1) lam
      fun j ↦ by linarith [hAlg i j]
  rw [hS1]
  have hprod :
      (∏ i, (MvPolynomial.C (α i) *
          (1 + ∑ j, MvPolynomial.C (1 - u i j) * MvPolynomial.X j) +
        MvPolynomial.C (1 - α i) * (1 + ∑ j, MvPolynomial.X j)) ^ y.val i) =
      ∏ i, (1 + ∑ j, MvPolynomial.C (1 - u i j) *
        (MvPolynomial.C (lam j) * MvPolynomial.X j)) ^ y.val i :=
    Finset.prod_congr rfl fun i _ ↦ congrArg (· ^ y.val i) (hTi i)
  rw [hprod]
  simp only [finiteGenPoly_def, map_mul, map_pow, map_prod, map_add, map_one, map_sum,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

end

end

end Papers.arxiv_2502_05455

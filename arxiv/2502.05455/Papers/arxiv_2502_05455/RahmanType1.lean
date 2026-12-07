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

public import Papers.arxiv_2502_05455.RahmanGenAction
public import Papers.arxiv_2502_05455.RankOneSecular
public import Papers.arxiv_2502_05455.FermionAlgebra

/-!
# Type (1) Rahman Polynomials and Exactly Solvable Type (1) Rahman Fermions

Formalizes Section 4.1 (`main.tex:665-778`) of `arXiv:2502.05455v2` under standard Lean axioms:
- Secular matrix `rahman1F`, eigenvalues `rahman1Lam` in `(0, 1)`, and multiplicative spectrum
  `rahman1Energy` in `(0, 1]` (strictly `< 1` for `m ≠ 0`),
- Hypergeometric parameter matrix `rahman1U`, terminating Aomoto–Gelfand polynomials `rahman1Poly`,
  left-eigenvector relation `rahmanKernel1_left_eig` for `rahmanKernel1`, dual parameters
  `rahman1PBar`, and multinomial orthogonality `rahman1Poly_orthogonality`,
- Symmetric lattice Hamiltonian `rahman1Ham` and complete orthonormal eigenbasis `rahman1Phi`,
- Abstract CAR algebra diagonalization and concrete `FiniteFockSpace` realization for the
  Type (1) Rahman fermion system, together with non-vacuity witness `rahman1_standing_witness`.
-/

namespace Papers.arxiv_2502_05455

open scoped Matrix

public section

noncomputable section

/-! ### 1. Secular Matrix, Eigenvalues, and Multiplicative Spectrum -/

/-- Secular rank-one matrix `F^{(1)}(α, β) = diag(α) - α βᵀ`. -/
def rahman1F {n : ℕ} (α β : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal α - Matrix.vecMulVec α β

/-- Unfolding lemma for `rahman1F`. -/
theorem rahman1F_def {n : ℕ} (α β : Fin n → ℝ) :
    rahman1F α β = Matrix.diagonal α - Matrix.vecMulVec α β := (rfl)

/-- Entrywise formula for `rahman1F`. -/
theorem rahman1F_apply {n : ℕ} (α β : Fin n → ℝ) (i j : Fin n) :
    rahman1F α β i j = -(α i * β j) + if i = j then α i else 0 := by
  simp [rahman1F_def, Matrix.diagonal_apply, Matrix.vecMulVec_apply, sub_eq_neg_add]

/-- Sorted interlacing eigenvalues `λ_j` of `F^{(1)}(α, β)`. -/
def rahman1Lam {n : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (j : Fin n) : ℝ :=
  rankOneSubSortedEig hα_inj (fun k ↦ mul_pos (hα0 k) (hβ0 k)) j

/-- Unfolding lemma for `rahman1Lam`. -/
theorem rahman1Lam_def {n : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (j : Fin n) :
    rahman1Lam hα0 hα_inj hβ0 j =
      rankOneSubSortedEig hα_inj (fun k ↦ mul_pos (hα0 k) (hβ0 k)) j := (rfl)

/-- Strict monotonicity of the eigenvalues `rahman1Lam`. -/
theorem rahman1Lam_strictMono {n : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) :
    StrictMono (rahman1Lam hα0 hα_inj hβ0) :=
  rankOneSubSortedEig_strictMono hα_inj (fun k ↦ mul_pos (hα0 k) (hβ0 k))

/-- Every eigenvalue `rahman1Lam` avoids all diagonal poles `α i`. -/
theorem rahman1Lam_ne_pole {n : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (i j : Fin n) :
    α i ≠ rahman1Lam hα0 hα_inj hβ0 j :=
  rankOneSubSortedEig_ne_pole hα_inj (fun k ↦ mul_pos (hα0 k) (hβ0 k)) j i

/-- Secular equation `∑ i, α i * β i / (α i - λ_j) = 1` for `rahman1Lam`. -/
theorem rahman1Lam_secular {n : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (j : Fin n) :
    ∑ i, α i * β i / (α i - rahman1Lam hα0 hα_inj hβ0 j) = 1 := by
  simpa [rahman1Lam_def, Matrix.rationalSecular_def] using
    rankOneSubSortedEig_secular hα_inj (fun k ↦ mul_pos (hα0 k) (hβ0 k)) j

/-- Characteristic determinant characterization for `rahman1F α β`. -/
theorem rahman1Lam_charDet_iff {n : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (μ : ℝ) :
    (μ • (1 : Matrix (Fin n) (Fin n) ℝ) - rahman1F α β).det = 0 ↔
      ∃ j, μ = rahman1Lam hα0 hα_inj hβ0 j := by
  rw [rahman1F_def]
  exact rankOneSubSortedEig_charDet_iff hα_inj (fun k ↦ mul_pos (hα0 k) (hβ0 k))
    (fun k ↦ rfl) μ

/-- Strict positivity `0 < λ_j` of every Type (1) eigenvalue when `∑ i, β i < 1`. -/
theorem rahman1Lam_pos {n : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1) (j : Fin n) :
    0 < rahman1Lam hα0 hα_inj hβ0 j := by
  refine rankOneSubSortedEig_pos_of_pos_of_lt_one hα_inj (fun k ↦ mul_pos (hα0 k) (hβ0 k))
    hα0 ?_ j
  have hsum : ∑ k, α k * β k / α k = ∑ k, β k :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hk : α k ≠ 0 := (hα0 k).ne'
      field_simp [hk]
  rwa [hsum]

/-- Strict upper bound `λ_j < 1` for every Type (1) eigenvalue when `α < 1`. -/
theorem rahman1Lam_lt_one {n : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (j : Fin n) :
    rahman1Lam hα0 hα_inj hβ0 j < 1 :=
  (rankOneSubSortedEig_lt hα_inj (fun k ↦ mul_pos (hα0 k) (hβ0 k)) j).trans
    (hα1 (Tuple.sort α j))

/-- Multiplicative eigenvalue spectrum `E(m) = ∏ j, λ_j ^ m_j` on `Site n N`. -/
def rahman1Energy {n N : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (m : Site n N) : ℝ :=
  ∏ j, rahman1Lam hα0 hα_inj hβ0 j ^ m.val j

/-- Unfolding lemma for `rahman1Energy`. -/
theorem rahman1Energy_def {n N : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (m : Site n N) :
    rahman1Energy hα0 hα_inj hβ0 m = ∏ j, rahman1Lam hα0 hα_inj hβ0 j ^ m.val j := by rfl

/-- Ground-state eigenvalue `E(0) = 1`. -/
theorem rahman1Energy_zero {n N : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) :
    rahman1Energy hα0 hα_inj hβ0 (0 : Site n N) = 1 := by
  simp [rahman1Energy_def, Site.zero_val]

/-- Strict positivity `0 < E(m)` of the multiplicative Type (1) spectrum. -/
theorem rahman1Energy_pos {n N : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1)
    (m : Site n N) : 0 < rahman1Energy hα0 hα_inj hβ0 m :=
  Finset.prod_pos fun j _ ↦ pow_pos (rahman1Lam_pos hα0 hα_inj hβ0 hβsum j) (m.val j)

/-- Upper bound `E(m) ≤ 1` on the multiplicative Type (1) spectrum. -/
theorem rahman1Energy_le_one {n N : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i)
    (hβsum : ∑ i, β i < 1) (m : Site n N) : rahman1Energy hα0 hα_inj hβ0 m ≤ 1 :=
  Finset.prod_le_one₀
    (fun j _ ↦ pow_nonneg (rahman1Lam_pos hα0 hα_inj hβ0 hβsum j).le (m.val j))
    (fun j _ ↦ pow_le_one₀ (rahman1Lam_pos hα0 hα_inj hβ0 hβsum j).le
      (rahman1Lam_lt_one hα0 hα1 hα_inj hβ0 j).le)

/-- Perron–Frobenius spectral range `-1 < E(m) ≤ 1` for Type (1) Rahman polynomials. -/
theorem neg_one_lt_rahman1Energy_le_one {n N : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i)
    (hβsum : ∑ i, β i < 1) (m : Site n N) :
    -1 < rahman1Energy hα0 hα_inj hβ0 m ∧ rahman1Energy hα0 hα_inj hβ0 m ≤ 1 :=
  ⟨by linarith [rahman1Energy_pos hα0 hα_inj hβ0 hβsum m],
    rahman1Energy_le_one hα0 hα1 hα_inj hβ0 hβsum m⟩

/-- Strict contraction `E(m) < 1` for every nonzero excitation `m ≠ 0`. -/
theorem rahman1Energy_lt_one_of_ne_zero {n N : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i)
    (hβsum : ∑ i, β i < 1) {m : Site n N} (hm : m ≠ 0) :
    rahman1Energy hα0 hα_inj hβ0 m < 1 := by
  have hex : ∃ j : Fin n, m.val j ≠ 0 := by
    by_contra h
    apply hm
    ext j
    have hj : m.val j = 0 := not_not.1 fun hne ↦ h ⟨j, hne⟩
    rw [hj, Site.zero_val]
  obtain ⟨j₀, hj₀⟩ := hex
  rw [rahman1Energy_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
  have h1 : rahman1Lam hα0 hα_inj hβ0 j₀ ^ m.val j₀ < 1 :=
    pow_lt_one₀ (rahman1Lam_pos hα0 hα_inj hβ0 hβsum j₀).le
      (rahman1Lam_lt_one hα0 hα1 hα_inj hβ0 j₀) hj₀
  have h1_nonneg : 0 ≤ rahman1Lam hα0 hα_inj hβ0 j₀ ^ m.val j₀ :=
    pow_nonneg (rahman1Lam_pos hα0 hα_inj hβ0 hβsum j₀).le _
  have h2_le : ∏ j ∈ Finset.univ.erase j₀, rahman1Lam hα0 hα_inj hβ0 j ^ m.val j ≤ 1 :=
    Finset.prod_le_one₀
      (fun j _ ↦ pow_nonneg (rahman1Lam_pos hα0 hα_inj hβ0 hβsum j).le _)
      (fun j _ ↦ pow_le_one₀ (rahman1Lam_pos hα0 hα_inj hβ0 hβsum j).le
        (rahman1Lam_lt_one hα0 hα1 hα_inj hβ0 j).le)
  exact (mul_le_of_le_one_right h1_nonneg h2_le).trans_lt h1

/-! ### 2. Parameter Matrix `u`, Left-Eigenvector Equation, and Orthogonality -/

/-- Parameter matrix `u_{ij} = α_i (λ_j - 1) / (λ_j - α_i)` for Type (1) Rahman polynomials. -/
def rahman1U {n : ℕ} (α β : Fin n → ℝ) (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    α i * (rahman1Lam hα0 hα_inj hβ0 j - 1) / (rahman1Lam hα0 hα_inj hβ0 j - α i)

/-- Unfolding lemma for `rahman1U`. -/
theorem rahman1U_def {n : ℕ} (α β : Fin n → ℝ) (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) :
    rahman1U α β hα0 hα_inj hβ0 =
      Matrix.of fun i j ↦
        α i * (rahman1Lam hα0 hα_inj hβ0 j - 1) / (rahman1Lam hα0 hα_inj hβ0 j - α i) := (rfl)

/-- Entrywise formula for `rahman1U`. -/
@[simp]
theorem rahman1U_apply {n : ℕ} (α β : Fin n → ℝ) (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (i j : Fin n) :
    rahman1U α β hα0 hα_inj hβ0 i j =
      α i * (rahman1Lam hα0 hα_inj hβ0 j - 1) / (rahman1Lam hα0 hα_inj hβ0 j - α i) := (rfl)

/-- Terminating Type (1) Rahman polynomial `P_m(x; u)` on `Site n N`. -/
def rahman1Poly {n N : ℕ} (α β : Fin n → ℝ) (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (x m : Site n N) : ℝ :=
  aomotoPolyFinite N (rahman1U α β hα0 hα_inj hβ0) x.val m.val

/-- Unfolding lemma for `rahman1Poly`. -/
theorem rahman1Poly_def {n N : ℕ} (α β : Fin n → ℝ) (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (x m : Site n N) :
    rahman1Poly α β hα0 hα_inj hβ0 x m =
      aomotoPolyFinite N (rahman1U α β hα0 hα_inj hβ0) x.val m.val := (rfl)

/-- Constant normalization `P_0(x; u) = 1`. -/
theorem rahman1Poly_zero_right {n N : ℕ} (α β : Fin n → ℝ) (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (x : Site n N) :
    rahman1Poly α β hα0 hα_inj hβ0 x 0 = 1 :=
  aomotoPolyFinite_zero_right N (rahman1U α β hα0 hα_inj hβ0) x.val

/-- Constant normalization `P_m(0; u) = 1`. -/
theorem rahman1Poly_zero_left {n N : ℕ} (α β : Fin n → ℝ) (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (m : Site n N) :
    rahman1Poly α β hα0 hα_inj hβ0 0 m = 1 :=
  aomotoPolyFinite_zero_left N (rahman1U α β hα0 hα_inj hβ0) m.val

/-- Column-sum relation `∑ i, β_i u_{ij} = 1 - λ_j`. -/
theorem sum_β_mul_rahman1U {n : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (j : Fin n) :
    ∑ i, β i * rahman1U α β hα0 hα_inj hβ0 i j = 1 - rahman1Lam hα0 hα_inj hβ0 j := by
  have hterm : ∀ i, β i * rahman1U α β hα0 hα_inj hβ0 i j =
      (1 - rahman1Lam hα0 hα_inj hβ0 j) *
        (α i * β i / (α i - rahman1Lam hα0 hα_inj hβ0 j)) := by
    intro i
    have h1 : rahman1Lam hα0 hα_inj hβ0 j - α i ≠ 0 :=
      sub_ne_zero.2 (rahman1Lam_ne_pole hα0 hα_inj hβ0 i j).symm
    have h2 : α i - rahman1Lam hα0 hα_inj hβ0 j ≠ 0 :=
      sub_ne_zero.2 (rahman1Lam_ne_pole hα0 hα_inj hβ0 i j)
    rw [rahman1U_apply]
    field_simp
    ring
  simp_rw [hterm, ← Finset.mul_sum, rahman1Lam_secular, mul_one]

/-- Algebraic generating-function relation for Type (1) parameters `u_{ij}`. -/
theorem rahman1_genAlg {n : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (i j : Fin n) :
    α i * rahman1U α β hα0 hα_inj hβ0 i j +
        (1 - α i) * (1 - rahman1Lam hα0 hα_inj hβ0 j) =
      1 - rahman1Lam hα0 hα_inj hβ0 j * (1 - rahman1U α β hα0 hα_inj hβ0 i j) := by
  have hden : rahman1Lam hα0 hα_inj hβ0 j - α i ≠ 0 :=
    sub_ne_zero.2 (rahman1Lam_ne_pole hα0 hα_inj hβ0 i j).symm
  rw [rahman1U_apply]
  field_simp [hden]
  ring

/-- Left-eigenvector equation `∑ x, K^{(1)}(x, y) P_m(x; u) = E(m) P_m(y; u)`. -/
theorem rahmanKernel1_left_eig {n N : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (y m : Site n N) :
    ∑ x : Site n N, rahmanKernel1 α β x y * rahman1Poly α β hα0 hα_inj hβ0 x m =
      rahman1Energy hα0 hα_inj hβ0 m * rahman1Poly α β hα0 hα_inj hβ0 y m := by
  simp_rw [rahman1Poly_def, rahman1Energy_def]
  exact rahmanKernel1_left_eig_of_gen (sum_β_mul_rahman1U hα0 hα_inj hβ0)
    (rahman1_genAlg hα0 hα_inj hβ0) y m

/-- Row-sum orthogonality `∑ i, η_i u_{ij} = 1` for the Type (1) stationary vector `η`. -/
theorem sum_rahmanStationary1_mul_rahman1U {n : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (j : Fin n) :
    ∑ i, rahmanStationary1 α β i * rahman1U α β hα0 hα_inj hβ0 i j = 1 := by
  have hterm : ∀ i, β i / (1 - α i) * rahman1U α β hα0 hα_inj hβ0 i j =
      α i * β i / (1 - α i) + α i * β i / (α i - rahman1Lam hα0 hα_inj hβ0 j) := by
    intro i
    have h1 : 1 - α i ≠ 0 := sub_ne_zero.2 (hα1 i).ne'
    have h2 : rahman1Lam hα0 hα_inj hβ0 j - α i ≠ 0 :=
      sub_ne_zero.2 (rahman1Lam_ne_pole hα0 hα_inj hβ0 i j).symm
    have h3 : α i - rahman1Lam hα0 hα_inj hβ0 j ≠ 0 :=
      sub_ne_zero.2 (rahman1Lam_ne_pole hα0 hα_inj hβ0 i j)
    rw [rahman1U_apply]
    field_simp
    ring
  have hsum : ∑ i, β i / (1 - α i) * rahman1U α β hα0 hα_inj hβ0 i j = rahmanDenom1 α β := by
    simp_rw [hterm, Finset.sum_add_distrib, rahman1Lam_secular, rahmanDenom1_def]
    ring
  have hD_pos : 0 < rahmanDenom1 α β :=
    rahmanDenom1_pos (fun i ↦ (hα0 i).le) hα1 (fun i ↦ (hβ0 i).le)
  calc
    ∑ i, rahmanStationary1 α β i * rahman1U α β hα0 hα_inj hβ0 i j
      = (∑ i, β i / (1 - α i) * rahman1U α β hα0 hα_inj hβ0 i j) / rahmanDenom1 α β := by
          simp_rw [rahmanStationary1_def, div_mul_eq_mul_div, ← Finset.sum_div]
    _ = 1 := by rw [hsum, div_self hD_pos.ne']

private lemma sum_w_div_sub_mul_sub {n : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (j k : Fin n) :
    ∑ i, α i * β i / ((α i - rahman1Lam hα0 hα_inj hβ0 j) *
        (α i - rahman1Lam hα0 hα_inj hβ0 k)) =
      if j = k then ∑ l, α l * β l / (α l - rahman1Lam hα0 hα_inj hβ0 j) ^ 2 else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, sq]
  · simp only [hjk, ↓reduceIte]
    let w : Fin n → ℝ := fun l ↦ α l * β l
    have hw : ∀ l, 0 < w l := fun l ↦ mul_pos (hα0 l) (hβ0 l)
    let Nj : ℝ := ∑ l, w l / (α l - rahman1Lam hα0 hα_inj hβ0 j) ^ 2
    let Nk : ℝ := ∑ l, w l / (α l - rahman1Lam hα0 hα_inj hβ0 k) ^ 2
    have hNj_pos : 0 < Nj := Finset.sum_pos (fun l _ ↦ div_pos (hw l) (sq_pos_of_ne_zero
      (sub_ne_zero.2 (rahman1Lam_ne_pole hα0 hα_inj hβ0 l j)))) ⟨j, Finset.mem_univ j⟩
    have hNk_pos : 0 < Nk := Finset.sum_pos (fun l _ ↦ div_pos (hw l) (sq_pos_of_ne_zero
      (sub_ne_zero.2 (rahman1Lam_ne_pole hα0 hα_inj hβ0 l k)))) ⟨k, Finset.mem_univ k⟩
    have hsqrt_ne : Real.sqrt Nj * Real.sqrt Nk ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.2 hNj_pos).ne' (Real.sqrt_pos.2 hNk_pos).ne'
    have horth := rankOneSub_orth_cols hα_inj hw j k
    simp only [hjk, ↓reduceIte, dotProduct, rankOneSubOrthVec_def] at horth
    have hscaled :
        (∑ i, α i * β i / ((α i - rahman1Lam hα0 hα_inj hβ0 j) *
            (α i - rahman1Lam hα0 hα_inj hβ0 k))) / (Real.sqrt Nj * Real.sqrt Nk) = 0 := by
      rw [Finset.sum_div, ← horth]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq : Real.sqrt (w i) * Real.sqrt (w i) = α i * β i := Real.mul_self_sqrt (hw i).le
      dsimp only [Nj, Nk]
      calc
        α i * β i / ((α i - rahman1Lam hα0 hα_inj hβ0 j) *
              (α i - rahman1Lam hα0 hα_inj hβ0 k)) /
            (Real.sqrt (∑ l, w l / (α l - rahman1Lam hα0 hα_inj hβ0 j) ^ 2) *
              Real.sqrt (∑ l, w l / (α l - rahman1Lam hα0 hα_inj hβ0 k) ^ 2))
          = (Real.sqrt (w i) * Real.sqrt (w i)) /
                ((α i - rahman1Lam hα0 hα_inj hβ0 j) *
                  (α i - rahman1Lam hα0 hα_inj hβ0 k)) /
              (Real.sqrt (∑ l, w l / (α l - rahman1Lam hα0 hα_inj hβ0 j) ^ 2) *
                Real.sqrt (∑ l, w l / (α l - rahman1Lam hα0 hα_inj hβ0 k) ^ 2)) := by
              rw [hsq]
        _ = (Real.sqrt (w i) / (α i - rahman1Lam hα0 hα_inj hβ0 j) /
                Real.sqrt (∑ l, w l / (α l - rahman1Lam hα0 hα_inj hβ0 j) ^ 2)) *
              (Real.sqrt (w i) / (α i - rahman1Lam hα0 hα_inj hβ0 k) /
                Real.sqrt (∑ l, w l / (α l - rahman1Lam hα0 hα_inj hβ0 k) ^ 2)) := by
              simp only [div_eq_mul_inv, mul_inv]
              ring
    exact (div_eq_zero_iff.1 hscaled).resolve_right hsqrt_ne

/-- Weighted column cross-identity `∑ i, η_i (1 - u_{ij}) u_{ik}` with `(1 - α_i)` canceled. -/
theorem sum_rahmanStationary1_mul_one_sub_rahman1U_mul {n : ℕ} {α β : Fin n → ℝ}
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (j k : Fin n) :
    ∑ i, rahmanStationary1 α β i * (1 - rahman1U α β hα0 hα_inj hβ0 i j) *
        rahman1U α β hα0 hα_inj hβ0 i k =
      if j = k then
        rahman1Lam hα0 hα_inj hβ0 j * (rahman1Lam hα0 hα_inj hβ0 j - 1) *
          (∑ l, α l * β l / (α l - rahman1Lam hα0 hα_inj hβ0 j) ^ 2) / rahmanDenom1 α β
      else 0 := by
  have hterm : ∀ i,
      rahmanStationary1 α β i * (1 - rahman1U α β hα0 hα_inj hβ0 i j) *
          rahman1U α β hα0 hα_inj hβ0 i k =
        (rahman1Lam hα0 hα_inj hβ0 j * (rahman1Lam hα0 hα_inj hβ0 k - 1) / rahmanDenom1 α β) *
          (α i * β i / ((α i - rahman1Lam hα0 hα_inj hβ0 j) *
            (α i - rahman1Lam hα0 hα_inj hβ0 k))) := by
    intro i
    have h1 : 1 - α i ≠ 0 := sub_ne_zero.2 (hα1 i).ne'
    have h2 : rahman1Lam hα0 hα_inj hβ0 j - α i ≠ 0 :=
      sub_ne_zero.2 (rahman1Lam_ne_pole hα0 hα_inj hβ0 i j).symm
    have h3 : rahman1Lam hα0 hα_inj hβ0 k - α i ≠ 0 :=
      sub_ne_zero.2 (rahman1Lam_ne_pole hα0 hα_inj hβ0 i k).symm
    have h4 : α i - rahman1Lam hα0 hα_inj hβ0 j ≠ 0 :=
      sub_ne_zero.2 (rahman1Lam_ne_pole hα0 hα_inj hβ0 i j)
    have h5 : α i - rahman1Lam hα0 hα_inj hβ0 k ≠ 0 :=
      sub_ne_zero.2 (rahman1Lam_ne_pole hα0 hα_inj hβ0 i k)
    have hD : rahmanDenom1 α β ≠ 0 :=
      (rahmanDenom1_pos (fun l ↦ (hα0 l).le) hα1 (fun l ↦ (hβ0 l).le)).ne'
    rw [rahmanStationary1_def, rahman1U_apply, rahman1U_apply]
    field_simp
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_w_div_sub_mul_sub]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    ring
  · simp [hjk]

private lemma sum_rahmanStationary1_mul_rahman1U_mul_aux {n : ℕ} {α β : Fin n → ℝ}
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (j k : Fin n) :
    ∑ i, rahmanStationary1 α β i * rahman1U α β hα0 hα_inj hβ0 i j *
        rahman1U α β hα0 hα_inj hβ0 i k =
      1 + if j = k then
        rahman1Lam hα0 hα_inj hβ0 j * (1 - rahman1Lam hα0 hα_inj hβ0 j) *
          (∑ l, α l * β l / (α l - rahman1Lam hα0 hα_inj hβ0 j) ^ 2) / rahmanDenom1 α β
      else 0 := by
  have hsplit : ∀ i,
      rahmanStationary1 α β i * rahman1U α β hα0 hα_inj hβ0 i j *
          rahman1U α β hα0 hα_inj hβ0 i k =
        rahmanStationary1 α β i * rahman1U α β hα0 hα_inj hβ0 i k -
          rahmanStationary1 α β i * (1 - rahman1U α β hα0 hα_inj hβ0 i j) *
            rahman1U α β hα0 hα_inj hβ0 i k := fun i ↦ by ring
  simp_rw [hsplit, Finset.sum_sub_distrib, sum_rahmanStationary1_mul_rahman1U hα0 hα1 hα_inj hβ0,
    sum_rahmanStationary1_mul_one_sub_rahman1U_mul hα0 hα1 hα_inj hβ0]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    ring
  · simp [hjk]

/-- Dual parameter `p̄_j = (∑ i, η_i u_{ij}² - 1)⁻¹` for Type (1) Rahman polynomials. -/
def rahman1PBar {n : ℕ} (α β : Fin n → ℝ) (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (j : Fin n) : ℝ :=
  (∑ i, rahmanStationary1 α β i * rahman1U α β hα0 hα_inj hβ0 i j ^ 2 - 1)⁻¹

/-- Unfolding lemma for `rahman1PBar`. -/
theorem rahman1PBar_def {n : ℕ} (α β : Fin n → ℝ) (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (j : Fin n) :
    rahman1PBar α β hα0 hα_inj hβ0 j =
      (∑ i, rahmanStationary1 α β i * rahman1U α β hα0 hα_inj hβ0 i j ^ 2 - 1)⁻¹ := (rfl)

/-- Explicit closed form for `rahman1PBar` via eigenvector norm squared. -/
theorem rahman1PBar_eq_div {n : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (j : Fin n) :
    rahman1PBar α β hα0 hα_inj hβ0 j =
      rahmanDenom1 α β /
        (rahman1Lam hα0 hα_inj hβ0 j * (1 - rahman1Lam hα0 hα_inj hβ0 j) *
          ∑ l, α l * β l / (α l - rahman1Lam hα0 hα_inj hβ0 j) ^ 2) := by
  have hdiag := sum_rahmanStationary1_mul_rahman1U_mul_aux hα0 hα1 hα_inj hβ0 j j
  simp only [↓reduceIte] at hdiag
  have hsq : ∀ i,
      rahmanStationary1 α β i * rahman1U α β hα0 hα_inj hβ0 i j ^ 2 =
        rahmanStationary1 α β i * rahman1U α β hα0 hα_inj hβ0 i j *
          rahman1U α β hα0 hα_inj hβ0 i j := fun i ↦ by ring
  rw [rahman1PBar_def]
  simp_rw [hsq, hdiag, add_sub_cancel_left, inv_div]

/-- Strict positivity `0 < p̄_j` of every Type (1) dual parameter. -/
theorem rahman1PBar_pos {n : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i)
    (hβsum : ∑ i, β i < 1) (j : Fin n) : 0 < rahman1PBar α β hα0 hα_inj hβ0 j := by
  rw [rahman1PBar_eq_div hα0 hα1 hα_inj hβ0 j]
  have hD : 0 < rahmanDenom1 α β :=
    rahmanDenom1_pos (fun i ↦ (hα0 i).le) hα1 (fun i ↦ (hβ0 i).le)
  have hlam0 : 0 < rahman1Lam hα0 hα_inj hβ0 j := rahman1Lam_pos hα0 hα_inj hβ0 hβsum j
  have hlam1 : 0 < 1 - rahman1Lam hα0 hα_inj hβ0 j :=
    sub_pos.2 (rahman1Lam_lt_one hα0 hα1 hα_inj hβ0 j)
  have hsum : 0 < ∑ l, α l * β l / (α l - rahman1Lam hα0 hα_inj hβ0 j) ^ 2 :=
    Finset.sum_pos
      (fun l _ ↦ div_pos (mul_pos (hα0 l) (hβ0 l))
        (sq_pos_of_ne_zero (sub_ne_zero.2 (rahman1Lam_ne_pole hα0 hα_inj hβ0 l j))))
      ⟨j, Finset.mem_univ j⟩
  exact div_pos hD (mul_pos (mul_pos hlam0 hlam1) hsum)

/-- Weighted column orthogonality `∑ i, η_i u_{ij} u_{ik} = δ_{jk} p̄_j⁻¹ + 1`. -/
theorem sum_rahmanStationary1_mul_rahman1U_mul {n : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (j k : Fin n) :
    ∑ i, rahmanStationary1 α β i * rahman1U α β hα0 hα_inj hβ0 i j *
        rahman1U α β hα0 hα_inj hβ0 i k =
      if j = k then 1 + (rahman1PBar α β hα0 hα_inj hβ0 j)⁻¹ else 1 := by
  rw [sum_rahmanStationary1_mul_rahman1U_mul_aux hα0 hα1 hα_inj hβ0 j k]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, rahman1PBar_eq_div hα0 hα1 hα_inj hβ0 j, inv_div]
  · simp [hjk]

/-- Dual multinomial weight `W̄_n(m, N, p̄) = \binom{N}{m} ∏ j, p̄_j ^ m_j`. -/
def rahman1DualWeight {n N : ℕ} (α β : Fin n → ℝ) (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (m : Site n N) : ℝ :=
  multiChooseWeight (rahman1PBar α β hα0 hα_inj hβ0) m

/-- Unfolding lemma for `rahman1DualWeight`. -/
theorem rahman1DualWeight_def {n N : ℕ} (α β : Fin n → ℝ) (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (m : Site n N) :
    rahman1DualWeight α β hα0 hα_inj hβ0 m =
      multiChooseWeight (rahman1PBar α β hα0 hα_inj hβ0) m := by rfl

/-- Strict positivity `0 < W̄_n(m, N, p̄)` on every lattice point. -/
theorem rahman1DualWeight_pos {n N : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i)
    (hβsum : ∑ i, β i < 1) (m : Site n N) : 0 < rahman1DualWeight α β hα0 hα_inj hβ0 m :=
  multiChooseWeight_pos (rahman1PBar_pos hα0 hα1 hα_inj hβ0 hβsum) m

/-- Total dual weight identity `∑ m, W̄_n(m, N, p̄) = (1 + ∑ j, p̄_j)^N`. -/
theorem sum_rahman1DualWeight_eq {n N : ℕ} (α β : Fin n → ℝ) (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) :
    ∑ m : Site n N, rahman1DualWeight α β hα0 hα_inj hβ0 m =
      (1 + ∑ j, rahman1PBar α β hα0 hα_inj hβ0 j) ^ N :=
  sum_multiChooseWeight_eq (rahman1PBar α β hα0 hα_inj hβ0)

/-- Orthogonality relation for Type (1) Rahman polynomials `P_m(x; u)`. -/
theorem rahman1Poly_orthogonality {n N : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i)
    (hβsum : ∑ i, β i < 1) (m m' : Site n N) :
    ∑ x : Site n N,
        multinomialDist (rahmanStationary1 α β) x *
          rahman1Poly α β hα0 hα_inj hβ0 x m *
          rahman1Poly α β hα0 hα_inj hβ0 x m' =
      if m = m' then (rahman1DualWeight α β hα0 hα_inj hβ0 m)⁻¹ else 0 :=
  finiteGenPoly_orthogonality (rahmanStationary1 α β) (rahman1U α β hα0 hα_inj hβ0)
    (rahman1PBar α β hα0 hα_inj hβ0)
    (sum_rahmanStationary1_mul_rahman1U hα0 hα1 hα_inj hβ0)
    (sum_rahmanStationary1_mul_rahman1U_mul hα0 hα1 hα_inj hβ0)
    (fun j ↦ (rahman1PBar_pos hα0 hα1 hα_inj hβ0 hβsum j).ne') m m'

/-- Off-diagonal orthogonality `∑ x, W_n(x, N, η) P_m(x; u) P_{m'}(x; u) = 0` for `m ≠ m'`. -/
theorem rahman1Poly_orthogonality_of_ne {n N : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i)
    (hβsum : ∑ i, β i < 1) {m m' : Site n N} (hmm' : m ≠ m') :
    ∑ x : Site n N,
        multinomialDist (rahmanStationary1 α β) x *
          rahman1Poly α β hα0 hα_inj hβ0 x m *
          rahman1Poly α β hα0 hα_inj hβ0 x m' = 0 := by
  rw [rahman1Poly_orthogonality hα0 hα1 hα_inj hβ0 hβsum m m',
    ite_eq_right_iff.mpr fun h ↦ absurd h hmm']

/-! ### 3. Symmetric Hamiltonian and Orthonormal Eigenbasis -/

/-- Symmetric Type (1) Rahman lattice Hamiltonian `H^{(1)}(x, y)`. -/
def rahman1Ham {n N : ℕ} (α β : Fin n → ℝ) (x y : Site n N) : ℝ :=
  rahmanHamiltonian (rahmanKernel1 α β) (rahmanStationary1 α β) x y

/-- Unfolding lemma for `rahman1Ham`. -/
theorem rahman1Ham_def {n N : ℕ} (α β : Fin n → ℝ) (x y : Site n N) :
    rahman1Ham α β x y =
      rahmanHamiltonian (rahmanKernel1 α β) (rahmanStationary1 α β) x y := (rfl)

/-- Symmetry `H^{(1)}(x, y) = H^{(1)}(y, x)` from reversibility of `K^{(1)}`. -/
theorem rahman1Ham_symm {n N : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i < 1) (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1) (x y : Site n N) :
    rahman1Ham α β x y = rahman1Ham α β y x := by
  have hW : ∀ z : Site n N, 0 < multinomialDist (rahmanStationary1 α β) z :=
    multinomialDist_pos (rahmanStationary1_pos (fun i ↦ (hα0 i).le) hα1 hβ0)
      (sum_rahmanStationary1_lt_one (fun i ↦ (hα0 i).le) hα1 (fun i ↦ (hβ0 i).le) hβsum)
  have hD : rahmanDenom1 α β ≠ 0 :=
    (rahmanDenom1_pos (fun i ↦ (hα0 i).le) hα1 (fun i ↦ (hβ0 i).le)).ne'
  exact rahmanHamiltonian_symm_of_reversible hW
    (rahmanKernel1_reversible (fun i ↦ (hα1 i).ne) hD) x y

/-- Normalized orthonormal eigenfunction `φ̂_m(x; u) = √W(x) P_m(x; u) √W̄(m)`. -/
def rahman1Phi {n N : ℕ} (α β : Fin n → ℝ) (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (x m : Site n N) : ℝ :=
  finiteOrthonormalPhi (rahmanStationary1 α β) (rahman1PBar α β hα0 hα_inj hβ0)
    (rahman1U α β hα0 hα_inj hβ0) x m

/-- Unfolding lemma for `rahman1Phi`. -/
theorem rahman1Phi_def {n N : ℕ} (α β : Fin n → ℝ) (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (x m : Site n N) :
    rahman1Phi α β hα0 hα_inj hβ0 x m =
      finiteOrthonormalPhi (rahmanStationary1 α β) (rahman1PBar α β hα0 hα_inj hβ0)
        (rahman1U α β hα0 hα_inj hβ0) x m := (rfl)

/-- Product expansion of `rahman1Phi` in terms of `multinomialDist`, `rahman1Poly`, and
`rahman1DualWeight`. -/
theorem rahman1Phi_eq {n N : ℕ} (α β : Fin n → ℝ) (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (x m : Site n N) :
    rahman1Phi α β hα0 hα_inj hβ0 x m =
      Real.sqrt (multinomialDist (rahmanStationary1 α β) x) *
        rahman1Poly α β hα0 hα_inj hβ0 x m *
        Real.sqrt (rahman1DualWeight α β hα0 hα_inj hβ0 m) := by
  rw [rahman1Phi_def, finiteOrthonormalPhi_def, rahman1Poly_def, rahman1DualWeight_def]

/-- Eigenvalue equation `∑ y, H^{(1)}(x, y) φ̂_m(y; u) = E(m) φ̂_m(x; u)`. -/
theorem rahman1Ham_phi_eig {n N : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i)
    (hβsum : ∑ i, β i < 1) (x m : Site n N) :
    ∑ y : Site n N, rahman1Ham α β x y * rahman1Phi α β hα0 hα_inj hβ0 y m =
      rahman1Energy hα0 hα_inj hβ0 m * rahman1Phi α β hα0 hα_inj hβ0 x m := by
  have hW : ∀ z : Site n N, 0 < multinomialDist (rahmanStationary1 α β) z :=
    multinomialDist_pos (rahmanStationary1_pos (fun i ↦ (hα0 i).le) hα1 hβ0)
      (sum_rahmanStationary1_lt_one (fun i ↦ (hα0 i).le) hα1 (fun i ↦ (hβ0 i).le) hβsum)
  have hD : rahmanDenom1 α β ≠ 0 :=
    (rahmanDenom1_pos (fun i ↦ (hα0 i).le) hα1 (fun i ↦ (hβ0 i).le)).ne'
  rw [rahman1Energy_def]
  exact rahmanHamiltonian_eig_of_left_eig hW
    (rahmanKernel1_reversible (fun i ↦ (hα1 i).ne) hD)
    (by
      simpa only [rahman1Poly_def, rahman1Energy_def] using
        rahmanKernel1_left_eig hα0 hα_inj hβ0 x m)

/-- Orthonormality `∑ x, φ̂_m(x; u) φ̂_{m'}(x; u) = δ_{m, m'}`. -/
theorem rahman1Phi_orthonormal {n N : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i)
    (hβsum : ∑ i, β i < 1) (m m' : Site n N) :
    ∑ x : Site n N, rahman1Phi α β hα0 hα_inj hβ0 x m *
        rahman1Phi α β hα0 hα_inj hβ0 x m' =
      if m = m' then 1 else 0 :=
  finiteOrthonormalPhi_orthonormal
    (rahmanStationary1_pos (fun i ↦ (hα0 i).le) hα1 hβ0)
    (sum_rahmanStationary1_lt_one (fun i ↦ (hα0 i).le) hα1 (fun i ↦ (hβ0 i).le) hβsum)
    (rahman1PBar_pos hα0 hα1 hα_inj hβ0 hβsum)
    (sum_rahmanStationary1_mul_rahman1U hα0 hα1 hα_inj hβ0)
    (sum_rahmanStationary1_mul_rahman1U_mul hα0 hα1 hα_inj hβ0) m m'

/-- Completeness `∑ m, φ̂_m(x; u) φ̂_m(y; u) = δ_{x, y}`. -/
theorem rahman1Phi_complete {n N : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i)
    (hβsum : ∑ i, β i < 1) (x y : Site n N) :
    ∑ m : Site n N, rahman1Phi α β hα0 hα_inj hβ0 x m *
        rahman1Phi α β hα0 hα_inj hβ0 y m =
      if x = y then 1 else 0 :=
  finiteOrthonormalPhi_complete
    (rahmanStationary1_pos (fun i ↦ (hα0 i).le) hα1 hβ0)
    (sum_rahmanStationary1_lt_one (fun i ↦ (hα0 i).le) hα1 (fun i ↦ (hβ0 i).le) hβsum)
    (rahman1PBar_pos hα0 hα1 hα_inj hβ0 hβsum)
    (sum_rahmanStationary1_mul_rahman1U hα0 hα1 hα_inj hβ0)
    (sum_rahmanStationary1_mul_rahman1U_mul hα0 hα1 hα_inj hβ0) x y

/-! ### 4. Type (1) Rahman Fermion System (Abstract CAR & `FiniteFockSpace`) -/

/-- Bilinear Type (1) Rahman fermion Hamiltonian `H_f^{(1)} = ∑ x y, c_x† H^{(1)}(x, y) c_y`. -/
def rahman1FermionHam {n N : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    (α β : Fin n → ℝ) (c cDag : Site n N → A) : A :=
  fermionHamiltonian (rahman1Ham α β) c cDag

/-- Unfolding lemma for `rahman1FermionHam`. -/
theorem rahman1FermionHam_def {n N : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    (α β : Fin n → ℝ) (c cDag : Site n N → A) :
    rahman1FermionHam α β c cDag = fermionHamiltonian (rahman1Ham α β) c cDag := (rfl)

/-- Momentum-space annihilator `ĉ_m = ∑ x, φ̂_m(x; u) c_x`. -/
def rahman1ModeAnnihilate {n N : ℕ} {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (α β : Fin n → ℝ) (hα0 : ∀ i, 0 < α i) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (c : Site n N → A) (m : Site n N) : A :=
  modeAnnihilate (fun m x ↦ rahman1Phi α β hα0 hα_inj hβ0 x m) c m

/-- Unfolding lemma for `rahman1ModeAnnihilate`. -/
theorem rahman1ModeAnnihilate_def {n N : ℕ} {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (α β : Fin n → ℝ) (hα0 : ∀ i, 0 < α i) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (c : Site n N → A) (m : Site n N) :
    rahman1ModeAnnihilate α β hα0 hα_inj hβ0 c m =
      modeAnnihilate (fun m x ↦ rahman1Phi α β hα0 hα_inj hβ0 x m) c m := by rfl

/-- Momentum-space creator `ĉ_m† = ∑ x, φ̂_m(x; u) c_x†`. -/
def rahman1ModeCreate {n N : ℕ} {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (α β : Fin n → ℝ) (hα0 : ∀ i, 0 < α i) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (cDag : Site n N → A) (m : Site n N) : A :=
  modeCreate (fun m x ↦ rahman1Phi α β hα0 hα_inj hβ0 x m) cDag m

/-- Unfolding lemma for `rahman1ModeCreate`. -/
theorem rahman1ModeCreate_def {n N : ℕ} {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (α β : Fin n → ℝ) (hα0 : ∀ i, 0 < α i) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (cDag : Site n N → A) (m : Site n N) :
    rahman1ModeCreate α β hα0 hα_inj hβ0 cDag m =
      modeCreate (fun m x ↦ rahman1Phi α β hα0 hα_inj hβ0 x m) cDag m := by rfl

/-- Inverse mode expansion `∑ m, φ̂_m(x; u) ĉ_m = c_x`. -/
theorem rahman1ModeAnnihilate_inversion {n N : ℕ} {A : Type*} [AddCommGroup A] [Module ℝ A]
    {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1)
    (c : Site n N → A) (x : Site n N) :
    ∑ m : Site n N,
        rahman1Phi α β hα0 hα_inj hβ0 x m • rahman1ModeAnnihilate α β hα0 hα_inj hβ0 c m =
      c x :=
  modeAnnihilate_inversion (rahman1Phi_complete hα0 hα1 hα_inj hβ0 hβsum) c x

/-- Equivalence between position and momentum annihilator expansions. -/
theorem rahman1ModeAnnihilate_iff_inversion {n N : ℕ} {A : Type*} [AddCommGroup A] [Module ℝ A]
    {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1)
    (c cHat : Site n N → A) :
    (∀ m, cHat m = rahman1ModeAnnihilate α β hα0 hα_inj hβ0 c m) ↔
      (∀ x, c x = ∑ m, rahman1Phi α β hα0 hα_inj hβ0 x m • cHat m) := by
  constructor
  · intro h x
    simp_rw [h, rahman1ModeAnnihilate_inversion hα0 hα1 hα_inj hβ0 hβsum]
  · intro h m
    rw [rahman1ModeAnnihilate_def, modeAnnihilate_def]
    simp_rw [h, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, rahman1Phi_orthonormal hα0 hα1 hα_inj hβ0 hβsum m,
      ite_smul, one_smul, zero_smul]
    simp

/-- Inverse mode expansion `∑ m, φ̂_m(x; u) ĉ_m† = c_x†`. -/
theorem rahman1ModeCreate_inversion {n N : ℕ} {A : Type*} [AddCommGroup A] [Module ℝ A]
    {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1)
    (cDag : Site n N → A) (x : Site n N) :
    ∑ m : Site n N,
        rahman1Phi α β hα0 hα_inj hβ0 x m • rahman1ModeCreate α β hα0 hα_inj hβ0 cDag m =
      cDag x :=
  modeCreate_inversion (rahman1Phi_complete hα0 hα1 hα_inj hβ0 hβsum) cDag x

/-- Equivalence between position and momentum creator expansions. -/
theorem rahman1ModeCreate_iff_inversion {n N : ℕ} {A : Type*} [AddCommGroup A] [Module ℝ A]
    {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1)
    (cDag cDagHat : Site n N → A) :
    (∀ m, cDagHat m = rahman1ModeCreate α β hα0 hα_inj hβ0 cDag m) ↔
      (∀ x, cDag x = ∑ m, rahman1Phi α β hα0 hα_inj hβ0 x m • cDagHat m) := by
  constructor
  · intro h x
    simp_rw [h, rahman1ModeCreate_inversion hα0 hα1 hα_inj hβ0 hβsum]
  · intro h m
    rw [rahman1ModeCreate_def, modeCreate_def]
    simp_rw [h, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, rahman1Phi_orthonormal hα0 hα1 hα_inj hβ0 hβsum m,
      ite_smul, one_smul, zero_smul]
    simp

/-- Canonical anticommutation relations for the momentum-space Type (1) Rahman modes. -/
theorem isCarFamily_rahman1Mode {n N : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1)
    {c cDag : Site n N → A} (hcar : IsCarFamily c cDag) :
    IsCarFamily (rahman1ModeAnnihilate α β hα0 hα_inj hβ0 c)
      (rahman1ModeCreate α β hα0 hα_inj hβ0 cDag) :=
  isCarFamily_mode hcar (rahman1Phi_orthonormal hα0 hα1 hα_inj hβ0 hβsum)

/-- Diagonalization `H_f^{(1)} = ∑ m, E(m) ĉ_m† ĉ_m` in momentum-space modes. -/
theorem rahman1FermionHam_diag {n N : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1)
    (c cDag : Site n N → A) :
    rahman1FermionHam α β c cDag =
      ∑ m : Site n N, rahman1Energy hα0 hα_inj hβ0 m •
        (rahman1ModeCreate α β hα0 hα_inj hβ0 cDag m *
          rahman1ModeAnnihilate α β hα0 hα_inj hβ0 c m) :=
  fermionHamiltonian_diag (rahman1Phi_complete hα0 hα1 hα_inj hβ0 hβsum)
    (rahman1Ham_phi_eig hα0 hα1 hα_inj hβ0 hβsum) c cDag

/-- Commutator `[H_f^{(1)}, ĉ_m†] = E(m) ĉ_m†`. -/
theorem rahman1FermionHam_comm_create {n N : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1)
    {c cDag : Site n N → A} (hcar : IsCarFamily c cDag) (m : Site n N) :
    rahman1FermionHam α β c cDag * rahman1ModeCreate α β hα0 hα_inj hβ0 cDag m -
        rahman1ModeCreate α β hα0 hα_inj hβ0 cDag m * rahman1FermionHam α β c cDag =
      rahman1Energy hα0 hα_inj hβ0 m • rahman1ModeCreate α β hα0 hα_inj hβ0 cDag m :=
  fermionHamiltonian_comm_create hcar (rahman1Phi_complete hα0 hα1 hα_inj hβ0 hβsum)
    (rahman1Ham_phi_eig hα0 hα1 hα_inj hβ0 hβsum) m

/-- Commutator `[H_f^{(1)}, ĉ_m] = -E(m) ĉ_m`. -/
theorem rahman1FermionHam_comm_annihilate {n N : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1)
    {c cDag : Site n N → A} (hcar : IsCarFamily c cDag) (m : Site n N) :
    rahman1FermionHam α β c cDag * rahman1ModeAnnihilate α β hα0 hα_inj hβ0 c m -
        rahman1ModeAnnihilate α β hα0 hα_inj hβ0 c m * rahman1FermionHam α β c cDag =
      -(rahman1Energy hα0 hα_inj hβ0 m) • rahman1ModeAnnihilate α β hα0 hα_inj hβ0 c m :=
  fermionHamiltonian_comm_annihilate hcar (rahman1Phi_complete hα0 hα1 hα_inj hβ0 hβsum)
    (rahman1Ham_phi_eig hα0 hα1 hα_inj hβ0 hβsum) m

private lemma isCarFamily_finiteFock_rahman1Site {n N : ℕ} [LinearOrder (Site n N)] :
    IsCarFamily (finiteFockAnnihilate (I := Site n N)) (finiteFockCreate (I := Site n N)) := by
  have h := @isCarFamily_finiteFock (Site n N) (instFintypeSite n N) ‹_›
  convert h

/-- Concrete `FiniteFockSpace` Type (1) Rahman fermion Hamiltonian parameterized by an order on
`Site n N`. -/
def rahman1FiniteFockHam {n N : ℕ} [LinearOrder (Site n N)] (α β : Fin n → ℝ) :
    FiniteFockSpace (Site n N) →L[ℝ] FiniteFockSpace (Site n N) :=
  rahman1FermionHam α β (finiteFockAnnihilate (I := Site n N)) (finiteFockCreate (I := Site n N))

/-- Unfolding lemma for `rahman1FiniteFockHam`. -/
theorem rahman1FiniteFockHam_def {n N : ℕ} [LinearOrder (Site n N)] (α β : Fin n → ℝ) :
    rahman1FiniteFockHam α β =
      rahman1FermionHam α β (finiteFockAnnihilate (I := Site n N))
        (finiteFockCreate (I := Site n N)) := (rfl)

/-- Self-adjointness of `rahman1FiniteFockHam α β` on `FiniteFockSpace (Site n N)`. -/
theorem isSelfAdjoint_rahman1FiniteFockHam {n N : ℕ} [LinearOrder (Site n N)]
    {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1) :
    IsSelfAdjoint (rahman1FiniteFockHam (N := N) α β) := by
  rw [rahman1FiniteFockHam_def, rahman1FermionHam_def]
  exact isSelfAdjoint_finiteFockHamiltonian (I := Site n N)
    (rahman1Ham_symm hα0 hα1 hβ0 hβsum)

/-- CAR for the concrete `FiniteFockSpace` momentum-space Type (1) Rahman modes. -/
theorem isCarFamily_rahman1FiniteFockMode {n N : ℕ} [LinearOrder (Site n N)]
    {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1) :
    IsCarFamily
      (rahman1ModeAnnihilate α β hα0 hα_inj hβ0 (finiteFockAnnihilate (I := Site n N)))
      (rahman1ModeCreate α β hα0 hα_inj hβ0 (finiteFockCreate (I := Site n N))) :=
  isCarFamily_rahman1Mode hα0 hα1 hα_inj hβ0 hβsum isCarFamily_finiteFock_rahman1Site

/-- Adjoint relation from concrete `FiniteFockSpace` Type (1) Rahman mode creators to
annihilators. -/
theorem rahman1FiniteFockModeCreate_adjoint {n N : ℕ} [LinearOrder (Site n N)]
    {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (m : Site n N) :
    ContinuousLinearMap.adjoint
        (rahman1ModeCreate α β hα0 hα_inj hβ0 (finiteFockCreate (I := Site n N)) m) =
      rahman1ModeAnnihilate α β hα0 hα_inj hβ0 (finiteFockAnnihilate (I := Site n N)) m := by
  simp only [rahman1ModeCreate_def, rahman1ModeAnnihilate_def, modeCreate_def,
    modeAnnihilate_def, map_sum, map_smul, finiteFockCreate_adjoint]

/-- Adjoint relation from concrete `FiniteFockSpace` Type (1) Rahman mode annihilators to
creators. -/
theorem rahman1FiniteFockModeAnnihilate_adjoint {n N : ℕ} [LinearOrder (Site n N)]
    {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (m : Site n N) :
    ContinuousLinearMap.adjoint
        (rahman1ModeAnnihilate α β hα0 hα_inj hβ0 (finiteFockAnnihilate (I := Site n N)) m) =
      rahman1ModeCreate α β hα0 hα_inj hβ0 (finiteFockCreate (I := Site n N)) m := by
  rw [← rahman1FiniteFockModeCreate_adjoint hα0 hα_inj hβ0 m,
    ContinuousLinearMap.adjoint_adjoint]

/-- Diagonalization of `rahman1FiniteFockHam α β` on `FiniteFockSpace (Site n N)`. -/
theorem rahman1FiniteFockHam_diag {n N : ℕ} [LinearOrder (Site n N)]
    {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1) :
    rahman1FiniteFockHam α β =
      ∑ m : Site n N, rahman1Energy hα0 hα_inj hβ0 m •
        (rahman1ModeCreate α β hα0 hα_inj hβ0 (finiteFockCreate (I := Site n N)) m *
          rahman1ModeAnnihilate α β hα0 hα_inj hβ0 (finiteFockAnnihilate (I := Site n N)) m) :=
  rahman1FermionHam_diag hα0 hα1 hα_inj hβ0 hβsum
    (finiteFockAnnihilate (I := Site n N)) (finiteFockCreate (I := Site n N))

/-- Concrete `FiniteFockSpace` creation commutator `[H_f^{(1)}, ĉ_m†] = E(m) ĉ_m†`. -/
theorem rahman1FiniteFockHam_comm_create {n N : ℕ} [LinearOrder (Site n N)]
    {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1)
    (m : Site n N) :
    rahman1FiniteFockHam α β *
          rahman1ModeCreate α β hα0 hα_inj hβ0 (finiteFockCreate (I := Site n N)) m -
        rahman1ModeCreate α β hα0 hα_inj hβ0 (finiteFockCreate (I := Site n N)) m *
          rahman1FiniteFockHam α β =
      rahman1Energy hα0 hα_inj hβ0 m •
        rahman1ModeCreate α β hα0 hα_inj hβ0 (finiteFockCreate (I := Site n N)) m :=
  rahman1FermionHam_comm_create hα0 hα1 hα_inj hβ0 hβsum isCarFamily_finiteFock_rahman1Site m

/-- Concrete `FiniteFockSpace` annihilation commutator `[H_f^{(1)}, ĉ_m] = -E(m) ĉ_m`. -/
theorem rahman1FiniteFockHam_comm_annihilate {n N : ℕ} [LinearOrder (Site n N)]
    {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1)
    (m : Site n N) :
    rahman1FiniteFockHam α β *
          rahman1ModeAnnihilate α β hα0 hα_inj hβ0 (finiteFockAnnihilate (I := Site n N)) m -
        rahman1ModeAnnihilate α β hα0 hα_inj hβ0 (finiteFockAnnihilate (I := Site n N)) m *
          rahman1FiniteFockHam α β =
      -(rahman1Energy hα0 hα_inj hβ0 m) •
        rahman1ModeAnnihilate α β hα0 hα_inj hβ0 (finiteFockAnnihilate (I := Site n N)) m :=
  rahman1FermionHam_comm_annihilate hα0 hα1 hα_inj hβ0 hβsum
    isCarFamily_finiteFock_rahman1Site m

/-- Standing-hypothesis excitation existence (`2 ≤ n`, `n < N`): `Site n N` contains a nonzero
mode with `0 < E(m) < 1`. -/
theorem rahman1_exists_excite_energy_of_standing {n N : ℕ} (hn : 2 ≤ n) (hN : n < N)
    {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1) :
    ∃ m : Site n N, m ≠ 0 ∧ 0 < rahman1Energy hα0 hα_inj hβ0 m ∧
      rahman1Energy hα0 hα_inj hβ0 m < 1 := by
  have hn_pos : 0 < n := by omega
  have hN_pos : 0 < N := by omega
  let m : Site n N := siteStepUp (0 : Site n N) ⟨0, hn_pos⟩ (by simp [hN_pos])
  have hm_ne : m ≠ 0 := by
    intro h0
    have hval := congrArg (fun x : Site n N ↦ x.val ⟨0, hn_pos⟩) h0
    simp [m] at hval
  exact ⟨m, hm_ne, rahman1Energy_pos hα0 hα_inj hβ0 hβsum m,
    rahman1Energy_lt_one_of_ne_zero hα0 hα1 hα_inj hβ0 hβsum hm_ne⟩

/-- Non-vacuity witness instantiating `2 ≤ n`, `n < N`, injective `α ∈ (0, 1)`, `β > 0` with
`∑ β < 1`, a local `LinearOrder (Site 2 3)` instance, self-adjointness, CAR, and creation
commutator. -/
theorem rahman1_standing_witness :
    ∃ (n N : ℕ) (α β : Fin n → ℝ) (hα0 : ∀ i, 0 < α i)
      (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i),
      2 ≤ n ∧ n < N ∧ StrictMono α ∧ (∀ i, α i < 1) ∧ ∑ i, β i < 1 ∧
      ∃ (inst : LinearOrder (Site n N)),
        Nonempty (FiniteFockSpace (Site n N)) ∧
        IsSelfAdjoint (@rahman1FiniteFockHam n N inst α β) ∧
        IsCarFamily
          (rahman1ModeAnnihilate α β hα0 hα_inj hβ0
            (@finiteFockAnnihilate (Site n N) (instFintypeSite n N) inst))
          (rahman1ModeCreate α β hα0 hα_inj hβ0
            (@finiteFockCreate (Site n N) (instFintypeSite n N) inst)) ∧
        (∀ m : Site n N,
          @rahman1FiniteFockHam n N inst α β *
              rahman1ModeCreate α β hα0 hα_inj hβ0
                (@finiteFockCreate (Site n N) (instFintypeSite n N) inst) m -
            rahman1ModeCreate α β hα0 hα_inj hβ0
                (@finiteFockCreate (Site n N) (instFintypeSite n N) inst) m *
              @rahman1FiniteFockHam n N inst α β =
            rahman1Energy hα0 hα_inj hβ0 m •
              rahman1ModeCreate α β hα0 hα_inj hβ0
                (@finiteFockCreate (Site n N) (instFintypeSite n N) inst) m) := by
  let α : Fin 2 → ℝ := fun i ↦ ((i.1 : ℝ) + 1) / 4
  let β : Fin 2 → ℝ := fun i ↦ ((i.1 : ℝ) + 1) / 10
  have hα0 : ∀ i, 0 < α i := fun i ↦ by positivity
  have hα1 : ∀ i, α i < 1 := fun i ↦ by
    fin_cases i <;> norm_num [α]
  have hα_mono : StrictMono α := fun i j hij ↦ by
    dsimp only [α]
    have hij' : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.2 hij
    linarith
  have hβ0 : ∀ i, 0 < β i := fun i ↦ by positivity
  have hβsum : ∑ i, β i < 1 := by
    simp only [Fin.sum_univ_two, β]
    norm_num
  let instOrd : LinearOrder (Site 2 3) :=
    LinearOrder.lift' (Fintype.equivFin (Site 2 3)) (Fintype.equivFin (Site 2 3)).injective
  refine ⟨2, 3, α, β, hα0, hα_mono.injective, hβ0, by decide, by decide, hα_mono, hα1, hβsum,
    instOrd, ⟨0⟩, @isSelfAdjoint_rahman1FiniteFockHam 2 3 instOrd α β hα0 hα1 hβ0 hβsum,
    @isCarFamily_rahman1FiniteFockMode 2 3 instOrd α β hα0 hα1 hα_mono.injective hβ0 hβsum,
    @rahman1FiniteFockHam_comm_create 2 3 instOrd α β hα0 hα1 hα_mono.injective hβ0 hβsum⟩

end

end

end Papers.arxiv_2502_05455

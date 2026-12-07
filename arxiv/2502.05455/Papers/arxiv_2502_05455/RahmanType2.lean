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
# Type (2) Rahman Polynomials and Exactly Solvable Spinless Fermions

Formalizes the Type (2) multivariate Rahman orthogonal polynomials, reversible Markov-chain
left-eigenvector relations, symmetric Hamiltonian, orthonormal eigenbasis, and spinless fermion
diagonalization on `Site n N` and `FiniteFockSpace (Site n N)`.

Unlike the Type (1) system, the sum `∑ i, β i / α i` is not bounded by `1`, so the smallest
secular eigenvalue `rahman2Lam` can vanish or be strictly negative while always remaining in
`(-1, 1)`. All algebraic, orthogonality, completeness, and fermion proofs avoid dividing by
`rahman2Lam`, and explicit witnesses under the standing hypotheses realize both negative and zero
eigenvalues.

## Main declarations

* `rahman2F`, `rahman2Lam`, `rahman2Energy`: non-symmetric rank-one secular matrix, sorted
  interlacing eigenvalues in `(-1, 1)`, multiplicative energy spectrum in `(-1, 1]`, and
  concrete witnesses `rahman2_exists_neg_lam_witness` and `rahman2_exists_zero_lam_witness`.
* `rahman2U`, `rahman2Poly`, `rahmanKernel2_left_eig`: parameter matrix, terminating
  Aomoto–Gelfand polynomials, and left-eigenvector equation for `rahmanKernel2`.
* `rahman2PBar`, `rahman2DualWeight`, `rahman2Poly_orthogonality`: dual parameters, dual
  multinomial weights, and orthogonality under `multinomialDist (rahmanStationary2 α β)`.
* `rahman2Ham`, `rahman2Phi`, `rahman2Ham_phi_eig`, `rahman2Phi_orthonormal`,
  `rahman2Phi_complete`: symmetric lattice Hamiltonian and orthonormal eigenvector basis.
* `rahman2FermionHam`, `rahman2ModeAnnihilate`, `rahman2ModeCreate`, `rahman2FiniteFockHam`,
  `rahman2_standing_witness`: abstract CAR and concrete `FiniteFockSpace` fermion realizations.

## Source correspondence

Formalizes Section 4.2 (`main.tex:783-805`) of `arXiv:2502.05455v2` under standard Lean axioms.
-/

namespace Papers.arxiv_2502_05455

open scoped Matrix

public section

noncomputable section

/-! ### 1. Secular Matrix, Eigenvalues, and Multiplicative Spectrum -/

/-- Non-symmetric rank-one secular matrix `F^(2)(α, β)ᵢⱼ = -βⱼ + αᵢ δᵢⱼ`. -/
def rahman2F {n : ℕ} (α β : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal α - Matrix.vecMulVec 1 β

/-- Unfolding lemma for `rahman2F`. -/
theorem rahman2F_def {n : ℕ} (α β : Fin n → ℝ) :
    rahman2F α β = Matrix.diagonal α - Matrix.vecMulVec 1 β := (rfl)

/-- Entrywise formula for `rahman2F`. -/
theorem rahman2F_apply {n : ℕ} (α β : Fin n → ℝ) (i j : Fin n) :
    rahman2F α β i j = (if i = j then α i else 0) - β j := by
  simp [rahman2F_def, Matrix.diagonal_apply]

/-- Canonical strictly increasing interlacing eigenvalues of `rahman2F α β`. -/
def rahman2Lam {n : ℕ} {α β : Fin n → ℝ} (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (j : Fin n) : ℝ :=
  rankOneSubSortedEig hα_inj hβ0 j

/-- Unfolding lemma for `rahman2Lam`. -/
theorem rahman2Lam_def {n : ℕ} {α β : Fin n → ℝ} (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (j : Fin n) :
    rahman2Lam hα_inj hβ0 j = rankOneSubSortedEig hα_inj hβ0 j := (rfl)

/-- Strict monotonicity of the Type (2) secular eigenvalues. -/
theorem rahman2Lam_strictMono {n : ℕ} {α β : Fin n → ℝ} (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) : StrictMono (rahman2Lam hα_inj hβ0) :=
  rankOneSubSortedEig_strictMono hα_inj hβ0

/-- Every Type (2) secular eigenvalue avoids all diagonal poles `α i`. -/
theorem rahman2Lam_ne_pole {n : ℕ} {α β : Fin n → ℝ} (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (i j : Fin n) : α i ≠ rahman2Lam hα_inj hβ0 j :=
  rankOneSubSortedEig_ne_pole hα_inj hβ0 j i

/-- Secular equation satisfied by every Type (2) eigenvalue. -/
theorem rahman2Lam_secular {n : ℕ} {α β : Fin n → ℝ} (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (j : Fin n) :
    ∑ i, β i / (α i - rahman2Lam hα_inj hβ0 j) = 1 := by
  simpa [rahman2Lam_def, Matrix.rationalSecular_def] using
    rankOneSubSortedEig_secular hα_inj hβ0 j

/-- Characteristic determinant characterization for `rahman2F α β`. -/
theorem rahman2Lam_charDet_iff {n : ℕ} {α β : Fin n → ℝ} (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (μ : ℝ) :
    (μ • (1 : Matrix (Fin n) (Fin n) ℝ) - rahman2F α β).det = 0 ↔
      ∃ j, μ = rahman2Lam hα_inj hβ0 j := by
  rw [rahman2F_def]
  exact rankOneSubSortedEig_charDet_iff hα_inj hβ0 (a := 1) (b := β)
    (fun k ↦ one_mul (β k)) μ

/-- Upper bound `λ_j < α (Tuple.sort α j) < 1` on Type (2) eigenvalues. -/
theorem rahman2Lam_lt_one {n : ℕ} {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (j : Fin n) :
    rahman2Lam hα_inj hβ0 j < 1 :=
  (rankOneSubSortedEig_lt hα_inj hβ0 j).trans (hα1 (Tuple.sort α j))

/-- Strict lower bound `-1 < λ_j` on Type (2) eigenvalues when `α > 0` and `∑ i, β i < 1`. -/
theorem rahman2Lam_gt_neg_one {n : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1)
    (j : Fin n) : -1 < rahman2Lam hα_inj hβ0 j := by
  refine rankOneSubSortedEig_gt_of_lt_one hα_inj hβ0 (a := -1)
    (fun k ↦ by linarith [hα0 k]) ?_ j
  have hle : ∑ k, β k / (α k - (-1)) ≤ ∑ k, β k := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact div_le_self (hβ0 k).le (by linarith [hα0 k])
  exact hle.trans_lt hβsum

/-- Strict unit-interval bound `|λ_j| < 1` under the standing hypotheses. -/
theorem abs_rahman2Lam_lt_one {n : ℕ} {α β : Fin n → ℝ} (hα0 : ∀ i, 0 < α i)
    (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i)
    (hβsum : ∑ i, β i < 1) (j : Fin n) :
    |rahman2Lam hα_inj hβ0 j| < 1 :=
  abs_lt.2 ⟨rahman2Lam_gt_neg_one hα0 hα_inj hβ0 hβsum j,
    rahman2Lam_lt_one hα1 hα_inj hβ0 j⟩

/-- Multiplicative Type (2) energy spectrum `∏ j, λ_j ^ m_j` on `Site n N`. -/
def rahman2Energy {n N : ℕ} {α β : Fin n → ℝ} (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (m : Site n N) : ℝ :=
  ∏ j, rahman2Lam hα_inj hβ0 j ^ m.val j

/-- Unfolding lemma for `rahman2Energy`. -/
theorem rahman2Energy_def {n N : ℕ} {α β : Fin n → ℝ} (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (m : Site n N) :
    rahman2Energy hα_inj hβ0 m = ∏ j, rahman2Lam hα_inj hβ0 j ^ m.val j := by rfl

/-- Ground-state energy `E(0) = 1`. -/
theorem rahman2Energy_zero {n N : ℕ} {α β : Fin n → ℝ} (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) : rahman2Energy hα_inj hβ0 (0 : Site n N) = 1 := by
  simp [rahman2Energy_def, Site.zero_val]

/-- Strict spectral contraction `|E(m)| < 1` for every nonzero excitation `m ≠ 0`. -/
theorem abs_rahman2Energy_lt_one_of_ne_zero {n N : ℕ} {α β : Fin n → ℝ}
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1) {m : Site n N} (hm : m ≠ 0) :
    |rahman2Energy hα_inj hβ0 m| < 1 := by
  classical
  have hex : ∃ j : Fin n, m.val j ≠ 0 := by
    by_contra h
    apply hm
    ext j
    have hj : ¬ m.val j ≠ 0 := fun hne ↦ h ⟨j, hne⟩
    simp only [ne_eq, not_not] at hj
    exact hj
  obtain ⟨j₀, hj₀⟩ := hex
  rw [rahman2Energy_def, Finset.abs_prod]
  simp_rw [abs_pow]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
  have hj₀_lt : |rahman2Lam hα_inj hβ0 j₀| ^ m.val j₀ < 1 :=
    pow_lt_one₀ (abs_nonneg _) (abs_rahman2Lam_lt_one hα0 hα1 hα_inj hβ0 hβsum j₀) hj₀
  have hrest_nonneg : 0 ≤ ∏ j ∈ Finset.univ.erase j₀, |rahman2Lam hα_inj hβ0 j| ^ m.val j :=
    Finset.prod_nonneg fun j _ ↦ pow_nonneg (abs_nonneg _) _
  have hrest_le : ∏ j ∈ Finset.univ.erase j₀, |rahman2Lam hα_inj hβ0 j| ^ m.val j ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (abs_nonneg _) _) fun j _ ↦
      pow_le_one₀ (abs_nonneg _) (abs_rahman2Lam_lt_one hα0 hα1 hα_inj hβ0 hβsum j).le
  calc
    |rahman2Lam hα_inj hβ0 j₀| ^ m.val j₀ *
        ∏ j ∈ Finset.univ.erase j₀, |rahman2Lam hα_inj hβ0 j| ^ m.val j
      ≤ |rahman2Lam hα_inj hβ0 j₀| ^ m.val j₀ * 1 :=
        mul_le_mul_of_nonneg_left hrest_le (pow_nonneg (abs_nonneg _) _)
    _ < 1 := by linarith

/-- Absolute energy bound `|E(m)| ≤ 1` for all lattice modes `m`. -/
theorem abs_rahman2Energy_le_one {n N : ℕ} {α β : Fin n → ℝ}
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1) (m : Site n N) :
    |rahman2Energy hα_inj hβ0 m| ≤ 1 := by
  by_cases hm : m = 0
  · subst hm
    simp [rahman2Energy_zero]
  · exact (abs_rahman2Energy_lt_one_of_ne_zero hα0 hα1 hα_inj hβ0 hβsum hm).le

/-- Strict lower spectral bound `-1 < E(m)` for all lattice modes `m`. -/
theorem rahman2Energy_gt_neg_one {n N : ℕ} {α β : Fin n → ℝ}
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1) (m : Site n N) :
    -1 < rahman2Energy hα_inj hβ0 m := by
  by_cases hm : m = 0
  · subst hm
    rw [rahman2Energy_zero]
    norm_num
  · exact (abs_lt.1 (abs_rahman2Energy_lt_one_of_ne_zero hα0 hα1 hα_inj hβ0 hβsum hm)).1

/-- Upper spectral bound `E(m) ≤ 1` for all lattice modes `m`. -/
theorem rahman2Energy_le_one {n N : ℕ} {α β : Fin n → ℝ}
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1) (m : Site n N) :
    rahman2Energy hα_inj hβ0 m ≤ 1 :=
  (abs_le.1 (abs_rahman2Energy_le_one hα0 hα1 hα_inj hβ0 hβsum m)).2

/-- Strict upper spectral bound `E(m) < 1` for every nonzero excitation `m ≠ 0`. -/
theorem rahman2Energy_lt_one_of_ne_zero {n N : ℕ} {α β : Fin n → ℝ}
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (hβsum : ∑ i, β i < 1) {m : Site n N} (hm : m ≠ 0) :
    rahman2Energy hα_inj hβ0 m < 1 :=
  (abs_lt.1 (abs_rahman2Energy_lt_one_of_ne_zero hα0 hα1 hα_inj hβ0 hβsum hm)).2

private lemma rahman2_fin2_standing_params {α β : Fin 2 → ℝ}
    (ha₀ : 0 < α 0) (ha₀₁ : α 0 < α 1) (ha₁ : α 1 < 1)
    (hb₀ : 0 < β 0) (hb₁ : 0 < β 1) (hbsum : β 0 + β 1 < 1) :
    (∀ i, 0 < α i) ∧ (∀ i, α i < 1) ∧ StrictMono α ∧ (∀ i, 0 < β i) ∧ ∑ i, β i < 1 := by
  refine ⟨fun i ↦ by fin_cases i <;> [exact ha₀; exact ha₀.trans ha₀₁],
    fun i ↦ by fin_cases i <;> [exact ha₀₁.trans ha₁; exact ha₁],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i ↦ by fin_cases i <;> [exact hb₀; exact hb₁], ?_⟩
  simpa [Fin.sum_univ_two] using hbsum

/-- Witness under all standing hypotheses showing that the smallest Type (2) eigenvalue and an
excitation energy can be strictly negative. -/
theorem rahman2_exists_neg_lam_witness :
    ∃ (n N : ℕ) (α β : Fin n → ℝ)
      (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i),
      2 ≤ n ∧ n < N ∧ (∀ i, 0 < α i) ∧ (∀ i, α i < 1) ∧ StrictMono α ∧ ∑ i, β i < 1 ∧
      (∃ j : Fin n, rahman2Lam hα_inj hβ0 j < 0) ∧
      (∃ m : Site n N, rahman2Energy hα_inj hβ0 m < 0) := by
  let α : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 4 : ℝ) else 1 / 2
  let β : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 3 : ℝ) else 2 / 5
  obtain ⟨hα0, hα1, hα_mono, hβ0, hβsum⟩ := rahman2_fin2_standing_params (α := α) (β := β)
    (by norm_num [α]) (by norm_num [α]) (by norm_num [α])
    (by norm_num [β]) (by norm_num [β]) (by norm_num [β])
  have hlam0 : rahman2Lam hα_mono.injective hβ0 0 < 0 := by
    rw [rahman2Lam_def]
    refine rankOneSubSortedEig_zero_lt_of_one_lt hα_mono.injective hβ0 (by decide) hα0 ?_
    simp only [Fin.sum_univ_two, sub_zero, α, β]
    norm_num
  let m : Site 2 3 := ⟨fun i ↦ if i = 0 then 1 else 0, by simp⟩
  have hm : rahman2Energy hα_mono.injective hβ0 m < 0 := by
    simpa [rahman2Energy_def, m] using hlam0
  exact ⟨2, 3, α, β, hα_mono.injective, hβ0, by decide, by decide, hα0, hα1, hα_mono,
    hβsum, ⟨0, hlam0⟩, ⟨m, hm⟩⟩

/-- Witness under all standing hypotheses showing that the smallest Type (2) eigenvalue and a
nonzero excitation energy can vanish. -/
theorem rahman2_exists_zero_lam_witness :
    ∃ (n N : ℕ) (α β : Fin n → ℝ)
      (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i),
      2 ≤ n ∧ n < N ∧ (∀ i, 0 < α i) ∧ (∀ i, α i < 1) ∧ StrictMono α ∧ ∑ i, β i < 1 ∧
      (∃ j : Fin n, rahman2Lam hα_inj hβ0 j = 0) ∧
      (∃ m : Site n N, m ≠ 0 ∧ rahman2Energy hα_inj hβ0 m = 0) := by
  let α : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 2 : ℝ) else 3 / 4
  let β : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 4 : ℝ) else 3 / 8
  obtain ⟨hα0, hα1, hα_mono, hβ0, hβsum⟩ := rahman2_fin2_standing_params (α := α) (β := β)
    (by norm_num [α]) (by norm_num [α]) (by norm_num [α])
    (by norm_num [β]) (by norm_num [β]) (by norm_num [β])
  have hlam0 : rahman2Lam hα_mono.injective hβ0 0 = 0 := by
    rw [rahman2Lam_def]
    refine rankOneSubSortedEig_zero_eq_of_eq_one hα_mono.injective hβ0 (by decide) hα0 ?_
    simp only [Fin.sum_univ_two, sub_zero, α, β]
    norm_num
  let m : Site 2 3 := ⟨fun i ↦ if i = 0 then 1 else 0, by simp⟩
  have hm_ne : m ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : Site 2 3 ↦ x.val 0) h
    simp [m] at h0
  have hm_eq : rahman2Energy hα_mono.injective hβ0 m = 0 := by
    simp [rahman2Energy_def, m, hlam0]
  exact ⟨2, 3, α, β, hα_mono.injective, hβ0, by decide, by decide, hα0, hα1, hα_mono,
    hβsum, ⟨0, hlam0⟩, ⟨m, hm_ne, hm_eq⟩⟩

/-! ### 2. Parameter Matrix `u`, Left Eigenvectors, and Orthogonality -/

/-- Parameter matrix `uᵢⱼ = (λⱼ - 1) / (λⱼ - αᵢ)` for Type (2) Rahman polynomials. -/
def rahman2U {n : ℕ} (α β : Fin n → ℝ) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (rahman2Lam hα_inj hβ0 j - 1) / (rahman2Lam hα_inj hβ0 j - α i)

/-- Unfolding lemma for `rahman2U`. -/
theorem rahman2U_def {n : ℕ} (α β : Fin n → ℝ) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) :
    rahman2U α β hα_inj hβ0 =
      Matrix.of fun i j ↦
        (rahman2Lam hα_inj hβ0 j - 1) / (rahman2Lam hα_inj hβ0 j - α i) := (rfl)

/-- Entrywise formula for `rahman2U`. -/
theorem rahman2U_apply {n : ℕ} (α β : Fin n → ℝ) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (i j : Fin n) :
    rahman2U α β hα_inj hβ0 i j =
      (rahman2Lam hα_inj hβ0 j - 1) / (rahman2Lam hα_inj hβ0 j - α i) := (rfl)

/-- Multivariate Type (2) Rahman polynomial `P_m(x; u)` on `Site n N`. -/
def rahman2Poly {n N : ℕ} (α β : Fin n → ℝ) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (x m : Site n N) : ℝ :=
  aomotoPolyFinite N (rahman2U α β hα_inj hβ0) x.val m.val

/-- Unfolding lemma for `rahman2Poly`. -/
theorem rahman2Poly_def {n N : ℕ} (α β : Fin n → ℝ) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (x m : Site n N) :
    rahman2Poly α β hα_inj hβ0 x m =
      aomotoPolyFinite N (rahman2U α β hα_inj hβ0) x.val m.val := (rfl)

/-- Constant normalization `P₀(x; u) = 1`. -/
theorem rahman2Poly_zero_right {n N : ℕ} (α β : Fin n → ℝ) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (x : Site n N) :
    rahman2Poly α β hα_inj hβ0 x 0 = 1 :=
  aomotoPolyFinite_zero_right N (rahman2U α β hα_inj hβ0) x.val

/-- Constant normalization `P_m(0; u) = 1`. -/
theorem rahman2Poly_zero_left {n N : ℕ} (α β : Fin n → ℝ) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (m : Site n N) :
    rahman2Poly α β hα_inj hβ0 0 m = 1 :=
  aomotoPolyFinite_zero_left N (rahman2U α β hα_inj hβ0) m.val

/-- Column-weighted identity `∑ i, βᵢ uᵢⱼ = 1 - λⱼ`. -/
theorem sum_β_mul_rahman2U {n : ℕ} (α β : Fin n → ℝ) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (j : Fin n) :
    ∑ i, β i * rahman2U α β hα_inj hβ0 i j = 1 - rahman2Lam hα_inj hβ0 j := by
  have hterm : ∀ i, β i * rahman2U α β hα_inj hβ0 i j =
      (1 - rahman2Lam hα_inj hβ0 j) * (β i / (α i - rahman2Lam hα_inj hβ0 j)) := by
    intro i
    have hden : rahman2Lam hα_inj hβ0 j - α i ≠ 0 :=
      sub_ne_zero.2 (rahman2Lam_ne_pole hα_inj hβ0 i j).symm
    have hden' : α i - rahman2Lam hα_inj hβ0 j ≠ 0 :=
      sub_ne_zero.2 (rahman2Lam_ne_pole hα_inj hβ0 i j)
    rw [rahman2U_apply]
    field_simp [hden, hden']
    ring
  simp_rw [hterm, ← Finset.mul_sum, rahman2Lam_secular hα_inj hβ0 j, mul_one]

/-- Generating-function algebraic relation `αᵢ uᵢⱼ = 1 - λⱼ (1 - uᵢⱼ)`. -/
theorem rahman2_genAlg {n : ℕ} (α β : Fin n → ℝ) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (i j : Fin n) :
    α i * rahman2U α β hα_inj hβ0 i j =
      1 - rahman2Lam hα_inj hβ0 j * (1 - rahman2U α β hα_inj hβ0 i j) := by
  have hden : rahman2Lam hα_inj hβ0 j - α i ≠ 0 :=
    sub_ne_zero.2 (rahman2Lam_ne_pole hα_inj hβ0 i j).symm
  rw [rahman2U_apply]
  field_simp [hden]
  ring

/-- Left-eigenvector equation `∑ x, K^(2)(x, y) P_m(x; u) = E(m) P_m(y; u)`. -/
theorem rahmanKernel2_left_eig {n N : ℕ} {α β : Fin n → ℝ} (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (y m : Site n N) :
    ∑ x : Site n N, rahmanKernel2 α β x y * rahman2Poly α β hα_inj hβ0 x m =
      rahman2Energy hα_inj hβ0 m * rahman2Poly α β hα_inj hβ0 y m := by
  simpa only [rahman2Poly_def, rahman2Energy_def] using
    rahmanKernel2_left_eig_of_gen (sum_β_mul_rahman2U α β hα_inj hβ0)
      (rahman2_genAlg α β hα_inj hβ0) y m

/-- Dual parameter `p̄ⱼ = (∑ i, ηᵢ uᵢⱼ² - 1)⁻¹` for Type (2) orthogonality. -/
def rahman2PBar {n : ℕ} (α β : Fin n → ℝ) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (j : Fin n) : ℝ :=
  (∑ i, rahmanStationary2 α β i * rahman2U α β hα_inj hβ0 i j ^ 2 - 1)⁻¹

/-- Unfolding lemma for `rahman2PBar`. -/
theorem rahman2PBar_def {n : ℕ} (α β : Fin n → ℝ) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (j : Fin n) :
    rahman2PBar α β hα_inj hβ0 j =
      (∑ i, rahmanStationary2 α β i * rahman2U α β hα_inj hβ0 i j ^ 2 - 1)⁻¹ := (rfl)

private lemma rahman2_normSq_pos {n : ℕ} {α β : Fin n → ℝ}
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (j : Fin n) :
    0 < ∑ l, β l / (α l - rahman2Lam hα_inj hβ0 j) ^ 2 := by
  refine Finset.sum_pos' (fun l _ ↦ div_nonneg (hβ0 l).le (sq_nonneg _))
    ⟨j, Finset.mem_univ j, ?_⟩
  have hne : α j - rahman2Lam hα_inj hβ0 j ≠ 0 :=
    sub_ne_zero.2 (rahman2Lam_ne_pole hα_inj hβ0 j j)
  exact div_pos (hβ0 j) (sq_pos_of_ne_zero hne)

/-- Stationary row-sum identity `∑ i, ηᵢ uᵢⱼ = 1` for Type (2). -/
theorem sum_rahmanStationary2_mul_rahman2U {n : ℕ} {α β : Fin n → ℝ}
    (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (j : Fin n) :
    ∑ i, rahmanStationary2 α β i * rahman2U α β hα_inj hβ0 i j = 1 := by
  have hterm : ∀ i, (β i / (1 - α i)) * rahman2U α β hα_inj hβ0 i j =
      β i / (1 - α i) + β i / (α i - rahman2Lam hα_inj hβ0 j) := by
    intro i
    have h1a : 1 - α i ≠ 0 := (sub_pos.2 (hα1 i)).ne'
    have hlam : rahman2Lam hα_inj hβ0 j - α i ≠ 0 :=
      sub_ne_zero.2 (rahman2Lam_ne_pole hα_inj hβ0 i j).symm
    have hlam' : α i - rahman2Lam hα_inj hβ0 j ≠ 0 :=
      sub_ne_zero.2 (rahman2Lam_ne_pole hα_inj hβ0 i j)
    rw [rahman2U_apply]
    field_simp [h1a, hlam, hlam']
    ring
  have hsum : ∑ i, (β i / (1 - α i)) * rahman2U α β hα_inj hβ0 i j = rahmanDenom2 α β := by
    simp_rw [hterm, Finset.sum_add_distrib, rahman2Lam_secular hα_inj hβ0 j, rahmanDenom2_def,
      add_comm]
  have hD : rahmanDenom2 α β ≠ 0 := (rahmanDenom2_pos hα1 fun i ↦ (hβ0 i).le).ne'
  calc
    ∑ i, rahmanStationary2 α β i * rahman2U α β hα_inj hβ0 i j
      = (∑ i, (β i / (1 - α i)) * rahman2U α β hα_inj hβ0 i j) / rahmanDenom2 α β := by
        simp only [rahmanStationary2_def, div_mul_eq_mul_div, ← Finset.sum_div]
    _ = 1 := by rw [hsum, div_self hD]

private lemma sum_rahmanStationary2_mul_one_sub_u_mul_u {n : ℕ} {α β : Fin n → ℝ}
    (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (j k : Fin n) :
    ∑ i, rahmanStationary2 α β i * (1 - rahman2U α β hα_inj hβ0 i j) *
        rahman2U α β hα_inj hβ0 i k =
      if j = k then
        (rahman2Lam hα_inj hβ0 j - 1) *
          (∑ l, β l / (α l - rahman2Lam hα_inj hβ0 j) ^ 2) / rahmanDenom2 α β
      else 0 := by
  have hpt : ∀ i, (β i / (1 - α i)) * (1 - rahman2U α β hα_inj hβ0 i j) *
      rahman2U α β hα_inj hβ0 i k =
      (rahman2Lam hα_inj hβ0 k - 1) *
        (β i / ((α i - rahman2Lam hα_inj hβ0 j) * (α i - rahman2Lam hα_inj hβ0 k))) := by
    intro i
    have h1a : 1 - α i ≠ 0 := (sub_pos.2 (hα1 i)).ne'
    have hlj : rahman2Lam hα_inj hβ0 j - α i ≠ 0 :=
      sub_ne_zero.2 (rahman2Lam_ne_pole hα_inj hβ0 i j).symm
    have hlk : rahman2Lam hα_inj hβ0 k - α i ≠ 0 :=
      sub_ne_zero.2 (rahman2Lam_ne_pole hα_inj hβ0 i k).symm
    have hlj' : α i - rahman2Lam hα_inj hβ0 j ≠ 0 :=
      sub_ne_zero.2 (rahman2Lam_ne_pole hα_inj hβ0 i j)
    have hlk' : α i - rahman2Lam hα_inj hβ0 k ≠ 0 :=
      sub_ne_zero.2 (rahman2Lam_ne_pole hα_inj hβ0 i k)
    rw [rahman2U_apply, rahman2U_apply]
    field_simp [h1a, hlj, hlk, hlj', hlk']
    ring
  have hfac :
      ∑ i, rahmanStationary2 α β i * (1 - rahman2U α β hα_inj hβ0 i j) *
          rahman2U α β hα_inj hβ0 i k =
        (rahman2Lam hα_inj hβ0 k - 1) *
          (∑ i, β i / ((α i - rahman2Lam hα_inj hβ0 j) *
            (α i - rahman2Lam hα_inj hβ0 k))) / rahmanDenom2 α β := by
    have hdiv :
        ∑ i, rahmanStationary2 α β i * (1 - rahman2U α β hα_inj hβ0 i j) *
            rahman2U α β hα_inj hβ0 i k =
          (∑ i, (β i / (1 - α i)) * (1 - rahman2U α β hα_inj hβ0 i j) *
            rahman2U α β hα_inj hβ0 i k) / rahmanDenom2 α β := by
      simp_rw [rahmanStationary2_def, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hdiv, Finset.sum_congr rfl fun i _ ↦ hpt i, ← Finset.mul_sum]
  rw [hfac]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by rw [sq]
  · simp only [hjk, ↓reduceIte]
    have hMj := rahman2_normSq_pos hα_inj hβ0 j
    have hMk := rahman2_normSq_pos hα_inj hβ0 k
    have horth := rankOneSub_orth_cols hα_inj hβ0 j k
    simp only [hjk, ↓reduceIte, dotProduct, rankOneSubOrthVec_def, ← rahman2Lam_def] at horth
    have hprod_pos : 0 < Real.sqrt (∑ l, β l / (α l - rahman2Lam hα_inj hβ0 j) ^ 2) *
        Real.sqrt (∑ l, β l / (α l - rahman2Lam hα_inj hβ0 k) ^ 2) :=
      mul_pos (Real.sqrt_pos.2 hMj) (Real.sqrt_pos.2 hMk)
    have hsum_zero :
        ∑ i, β i / ((α i - rahman2Lam hα_inj hβ0 j) *
          (α i - rahman2Lam hα_inj hβ0 k)) = 0 := by
      have hmul :
          (Real.sqrt (∑ l, β l / (α l - rahman2Lam hα_inj hβ0 j) ^ 2) *
              Real.sqrt (∑ l, β l / (α l - rahman2Lam hα_inj hβ0 k) ^ 2))⁻¹ *
            ∑ i, β i / ((α i - rahman2Lam hα_inj hβ0 j) *
              (α i - rahman2Lam hα_inj hβ0 k)) = 0 := by
        rw [Finset.mul_sum, ← horth]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hne_j : α i - rahman2Lam hα_inj hβ0 j ≠ 0 :=
          sub_ne_zero.2 (rahman2Lam_ne_pole hα_inj hβ0 i j)
        have hne_k : α i - rahman2Lam hα_inj hβ0 k ≠ 0 :=
          sub_ne_zero.2 (rahman2Lam_ne_pole hα_inj hβ0 i k)
        have hSj :
            Real.sqrt (∑ l, β l / (α l - rahman2Lam hα_inj hβ0 j) ^ 2) ≠ 0 :=
          (Real.sqrt_pos.2 hMj).ne'
        have hSk :
            Real.sqrt (∑ l, β l / (α l - rahman2Lam hα_inj hβ0 k) ^ 2) ≠ 0 :=
          (Real.sqrt_pos.2 hMk).ne'
        field_simp [hne_j, hne_k, hSj, hSk]
        rw [Real.sq_sqrt (hβ0 i).le]
      exact (mul_eq_zero.1 hmul).resolve_left (inv_ne_zero hprod_pos.ne')
    rw [hsum_zero, mul_zero, zero_div]

/-- Closed-form ratio `p̄ⱼ = D₂ / ((1 - λⱼ) ∑ l, β_l / (α_l - λⱼ)^2)` valid even for `λⱼ ≤ 0`. -/
theorem rahman2PBar_eq_div {n : ℕ} {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (j : Fin n) :
    rahman2PBar α β hα_inj hβ0 j =
      rahmanDenom2 α β /
        ((1 - rahman2Lam hα_inj hβ0 j) *
          ∑ l, β l / (α l - rahman2Lam hα_inj hβ0 j) ^ 2) := by
  have h1 := sum_rahmanStationary2_mul_one_sub_u_mul_u hα1 hα_inj hβ0 j j
  simp only [↓reduceIte] at h1
  have hsplit :
      (∑ i, rahmanStationary2 α β i * (1 - rahman2U α β hα_inj hβ0 i j) *
          rahman2U α β hα_inj hβ0 i j) =
        (∑ i, rahmanStationary2 α β i * rahman2U α β hα_inj hβ0 i j) -
          ∑ i, rahmanStationary2 α β i * rahman2U α β hα_inj hβ0 i j ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsplit, sum_rahmanStationary2_mul_rahman2U hα1 hα_inj hβ0 j] at h1
  have hsub : ∑ i, rahmanStationary2 α β i * rahman2U α β hα_inj hβ0 i j ^ 2 - 1 =
      (1 - rahman2Lam hα_inj hβ0 j) *
        (∑ l, β l / (α l - rahman2Lam hα_inj hβ0 j) ^ 2) / rahmanDenom2 α β := by
    calc
      ∑ i, rahmanStationary2 α β i * rahman2U α β hα_inj hβ0 i j ^ 2 - 1
        = -(1 - ∑ i, rahmanStationary2 α β i * rahman2U α β hα_inj hβ0 i j ^ 2) := by ring
      _ = -(((rahman2Lam hα_inj hβ0 j - 1) *
            ∑ l, β l / (α l - rahman2Lam hα_inj hβ0 j) ^ 2) / rahmanDenom2 α β) := by rw [h1]
      _ = (1 - rahman2Lam hα_inj hβ0 j) *
            (∑ l, β l / (α l - rahman2Lam hα_inj hβ0 j) ^ 2) / rahmanDenom2 α β := by ring
  rw [rahman2PBar_def, hsub, inv_div]

/-- Strict positivity `0 < p̄ⱼ` of every Type (2) dual parameter (`1 - λⱼ > 0`). -/
theorem rahman2PBar_pos {n : ℕ} {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (j : Fin n) :
    0 < rahman2PBar α β hα_inj hβ0 j := by
  rw [rahman2PBar_eq_div hα1 hα_inj hβ0 j]
  exact div_pos (rahmanDenom2_pos hα1 fun i ↦ (hβ0 i).le)
    (mul_pos (sub_pos.2 (rahman2Lam_lt_one hα1 hα_inj hβ0 j))
      (rahman2_normSq_pos hα_inj hβ0 j))

/-- Weighted column orthogonality `∑ i, ηᵢ uᵢⱼ uᵢₖ = δⱼₖ p̄ⱼ⁻¹ + 1`. -/
theorem sum_rahmanStationary2_mul_rahman2U_mul {n : ℕ} {α β : Fin n → ℝ}
    (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (j k : Fin n) :
    ∑ i, rahmanStationary2 α β i * rahman2U α β hα_inj hβ0 i j *
        rahman2U α β hα_inj hβ0 i k =
      if j = k then 1 + (rahman2PBar α β hα_inj hβ0 j)⁻¹ else 1 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, rahman2PBar_def, inv_inv]
    have hsq : ∀ i, rahmanStationary2 α β i * rahman2U α β hα_inj hβ0 i j *
        rahman2U α β hα_inj hβ0 i j =
        rahmanStationary2 α β i * rahman2U α β hα_inj hβ0 i j ^ 2 := fun i ↦ by ring
    simp_rw [hsq]
    ring
  · simp only [hjk, ↓reduceIte]
    have h1 := sum_rahmanStationary2_mul_one_sub_u_mul_u hα1 hα_inj hβ0 j k
    simp only [hjk, ↓reduceIte] at h1
    have hsplit :
        (∑ i, rahmanStationary2 α β i * (1 - rahman2U α β hα_inj hβ0 i j) *
            rahman2U α β hα_inj hβ0 i k) =
          (∑ i, rahmanStationary2 α β i * rahman2U α β hα_inj hβ0 i k) -
            ∑ i, rahmanStationary2 α β i * rahman2U α β hα_inj hβ0 i j *
              rahman2U α β hα_inj hβ0 i k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsplit, sum_rahmanStationary2_mul_rahman2U hα1 hα_inj hβ0 k] at h1
    linarith

/-- Dual parameter sum identity `∑ j, p̄ⱼ = ∑ i, βᵢ / (1 - αᵢ)`. -/
theorem sum_rahman2PBar_eq {n : ℕ} {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) :
    ∑ j, rahman2PBar α β hα_inj hβ0 j = ∑ i, β i / (1 - α i) := by
  let v : Fin n → ℝ := fun k ↦ Real.sqrt (β k)
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun i ↦ 1 - α i) + Matrix.vecMulVec v v
  let q : Fin n → Fin n → ℝ := fun j ↦ rankOneSubOrthVec α β (rahman2Lam hα_inj hβ0 j)
  let D : ℝ := rahmanDenom2 α β
  have hD_pos : 0 < D := rahmanDenom2_pos hα1 fun i ↦ (hβ0 i).le
  let z : Fin n → ℝ := fun k ↦ (v k / (1 - α k)) / D
  have hB_eq : B = (1 : Matrix (Fin n) (Fin n) ℝ) -
      (Matrix.diagonal α - Matrix.vecMulVec v v) := by
    ext i k
    simp only [B, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply]
    by_cases hik : i = k <;> simp [hik]; ring
  have heig : ∀ j, B *ᵥ q j = (1 - rahman2Lam hα_inj hβ0 j) • q j := fun j ↦ by
    rw [hB_eq, Matrix.sub_mulVec, Matrix.one_mulVec]
    have hsub := rankOneSubOrthVec_eig hα_inj hβ0 j
    change (Matrix.diagonal α - Matrix.vecMulVec v v) *ᵥ q j = rahman2Lam hα_inj hβ0 j • q j
      at hsub
    rw [hsub, sub_smul, one_smul]
  have hBsym : Bᵀ = B := by
    simp [B, Matrix.transpose_add, Matrix.diagonal_transpose, Matrix.transpose_vecMulVec]
  have hvz : v ⬝ᵥ z = (∑ i, β i / (1 - α i)) / D := by
    simp only [dotProduct, v, z, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsq : Real.sqrt (β k) * Real.sqrt (β k) = β k := Real.mul_self_sqrt (hβ0 k).le
    calc
      Real.sqrt (β k) * (Real.sqrt (β k) / (1 - α k) / D)
        = (Real.sqrt (β k) * Real.sqrt (β k)) / (1 - α k) / D := by ring
      _ = β k / (1 - α k) / D := by rw [hsq]
  have hBz : B *ᵥ z = v := by
    ext i
    simp only [B, Matrix.add_mulVec, Matrix.mulVec_diagonal, Matrix.vecMulVec_mulVec,
      Pi.add_apply, op_smul_eq_smul, hvz]
    have h1a : 1 - α i ≠ 0 := (sub_pos.2 (hα1 i)).ne'
    have hD_sum : D = 1 + ∑ k, β k / (1 - α k) := rahmanDenom2_def α β
    dsimp [z]
    field_simp [h1a, hD_pos.ne']
    rw [hD_sum]
  have hqz : ∀ j, q j ⬝ᵥ z = (q j ⬝ᵥ v) / (1 - rahman2Lam hα_inj hβ0 j) := fun j ↦ by
    apply eq_div_of_mul_eq (sub_pos.2 (rahman2Lam_lt_one hα1 hα_inj hβ0 j)).ne'
    calc
      (q j ⬝ᵥ z) * (1 - rahman2Lam hα_inj hβ0 j)
        = ((1 - rahman2Lam hα_inj hβ0 j) • q j) ⬝ᵥ z := by
          rw [smul_dotProduct, smul_eq_mul, mul_comm]
      _ = (B *ᵥ q j) ⬝ᵥ z := by rw [heig j]
      _ = (q j ᵥ* Bᵀ) ⬝ᵥ z := by rw [Matrix.vecMul_transpose]
      _ = q j ⬝ᵥ (B *ᵥ z) := by rw [Matrix.dotProduct_mulVec, hBsym]
      _ = q j ⬝ᵥ v := by rw [hBz]
  have hqv : ∀ j, (q j ⬝ᵥ v) ^ 2 = (∑ l, β l / (α l - rahman2Lam hα_inj hβ0 j) ^ 2)⁻¹ := by
    intro j
    have hdot : q j ⬝ᵥ v =
        (∑ i, β i / (α i - rahman2Lam hα_inj hβ0 j)) /
          Real.sqrt (∑ l, β l / (α l - rahman2Lam hα_inj hβ0 j) ^ 2) := by
      simp only [dotProduct, q, v, rankOneSubOrthVec_def]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq : Real.sqrt (β i) * Real.sqrt (β i) = β i := Real.mul_self_sqrt (hβ0 i).le
      calc
        Real.sqrt (β i) / (α i - rahman2Lam hα_inj hβ0 j) /
            Real.sqrt (∑ l, β l / (α l - rahman2Lam hα_inj hβ0 j) ^ 2) * Real.sqrt (β i)
          = ((Real.sqrt (β i) * Real.sqrt (β i)) / (α i - rahman2Lam hα_inj hβ0 j)) /
              Real.sqrt (∑ l, β l / (α l - rahman2Lam hα_inj hβ0 j) ^ 2) := by ring
        _ = (β i / (α i - rahman2Lam hα_inj hβ0 j)) /
              Real.sqrt (∑ l, β l / (α l - rahman2Lam hα_inj hβ0 j) ^ 2) := by rw [hsq]
    rw [hdot, rahman2Lam_secular hα_inj hβ0 j, div_pow, one_pow,
      Real.sq_sqrt (rahman2_normSq_pos hα_inj hβ0 j).le, one_div]
  have hparseval : v ⬝ᵥ z = ∑ j, (q j ⬝ᵥ v) * (q j ⬝ᵥ z) := by
    have hrhs : ∑ j, (q j ⬝ᵥ v) * (q j ⬝ᵥ z) =
        ∑ i, ∑ k, (∑ j, q j i * q j k) * (v i * z k) := by
      simp_rw [dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrhs]
    have horth : ∀ i k, ∑ j, q j i * q j k = if i = k then 1 else 0 := fun i k ↦ by
      simpa only [q, rahman2Lam_def] using rankOneSub_orth_rows hα_inj hβ0 i k
    simp_rw [horth]
    simp [dotProduct]
  have hsum_inv :
      ∑ j, ((1 - rahman2Lam hα_inj hβ0 j) *
          ∑ l, β l / (α l - rahman2Lam hα_inj hβ0 j) ^ 2)⁻¹ =
        (∑ i, β i / (1 - α i)) / D := by
    rw [← hvz, hparseval]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hqz j, mul_div_assoc', ← sq, hqv j, mul_inv, div_eq_mul_inv, mul_comm]
  have hterm : ∀ j, rahman2PBar α β hα_inj hβ0 j =
      D * ((1 - rahman2Lam hα_inj hβ0 j) *
        ∑ l, β l / (α l - rahman2Lam hα_inj hβ0 j) ^ 2)⁻¹ := fun j ↦ by
    rw [rahman2PBar_eq_div hα1 hα_inj hβ0 j, div_eq_mul_inv]
  simp_rw [hterm, ← Finset.mul_sum, hsum_inv]
  exact mul_div_cancel₀ _ hD_pos.ne'

/-- Dual multinomial weight `W̄(m, N, p̄) = \binom{N}{m} ∏ j, p̄ⱼ ^ mⱼ` for Type (2). -/
def rahman2DualWeight {n N : ℕ} (α β : Fin n → ℝ) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (m : Site n N) : ℝ :=
  multiChooseWeight (rahman2PBar α β hα_inj hβ0) m

/-- Unfolding lemma for `rahman2DualWeight`. -/
theorem rahman2DualWeight_def {n N : ℕ} (α β : Fin n → ℝ) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (m : Site n N) :
    rahman2DualWeight α β hα_inj hβ0 m =
      multiChooseWeight (rahman2PBar α β hα_inj hβ0) m := by rfl

/-- Positivity of `rahman2DualWeight` on every lattice point. -/
theorem rahman2DualWeight_pos {n N : ℕ} {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (m : Site n N) :
    0 < rahman2DualWeight α β hα_inj hβ0 m :=
  multiChooseWeight_pos (rahman2PBar_pos hα1 hα_inj hβ0) m

/-- Total dual weight `∑ m, W̄(m, N, p̄) = (1 + ∑ j, p̄ⱼ)^N`. -/
theorem sum_rahman2DualWeight_eq {n N : ℕ} (α β : Fin n → ℝ) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) :
    ∑ m : Site n N, rahman2DualWeight α β hα_inj hβ0 m =
      (1 + ∑ j, rahman2PBar α β hα_inj hβ0 j) ^ N :=
  sum_multiChooseWeight_eq (rahman2PBar α β hα_inj hβ0)

/-- Total dual weight expressed directly in `(α, β)` via `rahmanDenom2`. -/
theorem sum_rahman2DualWeight_eq_denom {n N : ℕ} {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) :
    ∑ m : Site n N, rahman2DualWeight α β hα_inj hβ0 m = (rahmanDenom2 α β) ^ N := by
  rw [sum_rahman2DualWeight_eq, sum_rahman2PBar_eq hα1 hα_inj hβ0, rahmanDenom2_def]

/-- Orthogonality relation for multivariate Type (2) Rahman polynomials. -/
theorem rahman2Poly_orthogonality {n N : ℕ} {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (m m' : Site n N) :
    ∑ x : Site n N,
        multinomialDist (rahmanStationary2 α β) x *
          rahman2Poly α β hα_inj hβ0 x m *
          rahman2Poly α β hα_inj hβ0 x m' =
      if m = m' then (rahman2DualWeight α β hα_inj hβ0 m)⁻¹ else 0 := by
  simpa only [rahman2Poly_def, rahman2DualWeight_def] using
    finiteGenPoly_orthogonality (rahmanStationary2 α β) (rahman2U α β hα_inj hβ0)
      (rahman2PBar α β hα_inj hβ0) (sum_rahmanStationary2_mul_rahman2U hα1 hα_inj hβ0)
      (sum_rahmanStationary2_mul_rahman2U_mul hα1 hα_inj hβ0)
      (fun j ↦ (rahman2PBar_pos hα1 hα_inj hβ0 j).ne') m m'

/-- Off-diagonal orthogonality `∑ x, W(x) P_m(x) P_{m'}(x) = 0` for `m ≠ m'`. -/
theorem rahman2Poly_orthogonality_of_ne {n N : ℕ} {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) {m m' : Site n N} (hmm' : m ≠ m') :
    ∑ x : Site n N,
        multinomialDist (rahmanStationary2 α β) x *
          rahman2Poly α β hα_inj hβ0 x m *
          rahman2Poly α β hα_inj hβ0 x m' = 0 := by
  rw [rahman2Poly_orthogonality hα1 hα_inj hβ0 m m',
    ite_eq_right_iff.2 fun h ↦ absurd h hmm']

/-! ### 3. Symmetric Hamiltonian and Orthonormal Eigenbasis -/

/-- Symmetric Type (2) lattice Hamiltonian `H^(2)(x, y) = W(x)^{-1/2} K^(2)(x, y) W(y)^{1/2}`. -/
def rahman2Ham {n N : ℕ} (α β : Fin n → ℝ) (x y : Site n N) : ℝ :=
  rahmanHamiltonian (rahmanKernel2 α β) (rahmanStationary2 α β) x y

/-- Unfolding lemma for `rahman2Ham`. -/
theorem rahman2Ham_def {n N : ℕ} (α β : Fin n → ℝ) (x y : Site n N) :
    rahman2Ham α β x y =
      rahmanHamiltonian (rahmanKernel2 α β) (rahmanStationary2 α β) x y := (rfl)

/-- Symmetry `H^(2)(x, y) = H^(2)(y, x)` of the Type (2) lattice Hamiltonian. -/
theorem rahman2Ham_symm {n N : ℕ} {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1)
    (hβ0 : ∀ i, 0 < β i) (x y : Site n N) :
    rahman2Ham α β x y = rahman2Ham α β y x := by
  have hW : ∀ z : Site n N, 0 < multinomialDist (rahmanStationary2 α β) z := fun z ↦
    multinomialDist_pos (rahmanStationary2_pos hα1 hβ0)
      (sum_rahmanStationary2_lt_one hα1 fun i ↦ (hβ0 i).le) z
  have hrev : ∀ a b : Site n N,
      rahmanKernel2 α β a b * multinomialDist (rahmanStationary2 α β) b =
        rahmanKernel2 α β b a * multinomialDist (rahmanStationary2 α β) a :=
    rahmanKernel2_reversible (fun i ↦ (hα1 i).ne)
      (rahmanDenom2_pos hα1 fun i ↦ (hβ0 i).le).ne'
  exact rahmanHamiltonian_symm_of_reversible hW hrev x y

/-- Normalized orthonormal eigenfunction `Φ_m(x) = √W(x) P_m(x) √W̄(m)` for Type (2). -/
def rahman2Phi {n N : ℕ} (α β : Fin n → ℝ) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (x m : Site n N) : ℝ :=
  finiteOrthonormalPhi (rahmanStationary2 α β) (rahman2PBar α β hα_inj hβ0)
    (rahman2U α β hα_inj hβ0) x m

/-- Unfolding lemma for `rahman2Phi`. -/
theorem rahman2Phi_def {n N : ℕ} (α β : Fin n → ℝ) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (x m : Site n N) :
    rahman2Phi α β hα_inj hβ0 x m =
      finiteOrthonormalPhi (rahmanStationary2 α β) (rahman2PBar α β hα_inj hβ0)
        (rahman2U α β hα_inj hβ0) x m := (rfl)

/-- Product expansion of `rahman2Phi` in terms of `rahman2Poly` and `rahman2DualWeight`. -/
theorem rahman2Phi_eq {n N : ℕ} (α β : Fin n → ℝ) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (x m : Site n N) :
    rahman2Phi α β hα_inj hβ0 x m =
      Real.sqrt (multinomialDist (rahmanStationary2 α β) x) *
        rahman2Poly α β hα_inj hβ0 x m *
        Real.sqrt (rahman2DualWeight α β hα_inj hβ0 m) := by
  rw [rahman2Phi_def, finiteOrthonormalPhi_def, rahman2Poly_def, rahman2DualWeight_def]

/-- Eigenvalue equation `∑ y, H^(2)(x, y) Φ_m(y) = E(m) Φ_m(x)`. -/
theorem rahman2Ham_phi_eig {n N : ℕ} {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (x m : Site n N) :
    ∑ y : Site n N, rahman2Ham α β x y * rahman2Phi α β hα_inj hβ0 y m =
      rahman2Energy hα_inj hβ0 m * rahman2Phi α β hα_inj hβ0 x m := by
  have hW : ∀ z : Site n N, 0 < multinomialDist (rahmanStationary2 α β) z := fun z ↦
    multinomialDist_pos (rahmanStationary2_pos hα1 hβ0)
      (sum_rahmanStationary2_lt_one hα1 fun i ↦ (hβ0 i).le) z
  have hrev : ∀ a b : Site n N,
      rahmanKernel2 α β a b * multinomialDist (rahmanStationary2 α β) b =
        rahmanKernel2 α β b a * multinomialDist (rahmanStationary2 α β) a :=
    rahmanKernel2_reversible (fun i ↦ (hα1 i).ne)
      (rahmanDenom2_pos hα1 fun i ↦ (hβ0 i).le).ne'
  simp_rw [rahman2Ham_def, rahman2Phi_def]
  exact rahmanHamiltonian_eig_of_left_eig hW hrev (by
    simpa only [rahman2Poly_def, rahman2Energy_def] using
      rahmanKernel2_left_eig hα_inj hβ0 x m)

/-- Orthonormality `∑ x, Φ_m(x) Φ_{m'}(x) = δ_{m, m'}`. -/
theorem rahman2Phi_orthonormal {n N : ℕ} {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (m m' : Site n N) :
    ∑ x : Site n N, rahman2Phi α β hα_inj hβ0 x m * rahman2Phi α β hα_inj hβ0 x m' =
      if m = m' then 1 else 0 :=
  finiteOrthonormalPhi_orthonormal (rahmanStationary2_pos hα1 hβ0)
    (sum_rahmanStationary2_lt_one hα1 fun i ↦ (hβ0 i).le)
    (rahman2PBar_pos hα1 hα_inj hβ0)
    (sum_rahmanStationary2_mul_rahman2U hα1 hα_inj hβ0)
    (sum_rahmanStationary2_mul_rahman2U_mul hα1 hα_inj hβ0) m m'

/-- Completeness `∑ m, Φ_m(x) Φ_m(y) = δ_{x, y}`. -/
theorem rahman2Phi_complete {n N : ℕ} {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (x y : Site n N) :
    ∑ m : Site n N, rahman2Phi α β hα_inj hβ0 x m * rahman2Phi α β hα_inj hβ0 y m =
      if x = y then 1 else 0 :=
  finiteOrthonormalPhi_complete (rahmanStationary2_pos hα1 hβ0)
    (sum_rahmanStationary2_lt_one hα1 fun i ↦ (hβ0 i).le)
    (rahman2PBar_pos hα1 hα_inj hβ0)
    (sum_rahmanStationary2_mul_rahman2U hα1 hα_inj hβ0)
    (sum_rahmanStationary2_mul_rahman2U_mul hα1 hα_inj hβ0) x y

/-! ### 4. Type (2) Rahman Fermion Systems (Abstract CAR & `FiniteFockSpace`) -/

/-- Bilinear Type (2) Rahman fermion Hamiltonian `H_f^(2) = ∑ x y, c_x† H^(2)(x, y) c_y`. -/
def rahman2FermionHam {n N : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    (α β : Fin n → ℝ) (c cDag : Site n N → A) : A :=
  fermionHamiltonian (rahman2Ham α β) c cDag

/-- Unfolding lemma for `rahman2FermionHam`. -/
theorem rahman2FermionHam_def {n N : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    (α β : Fin n → ℝ) (c cDag : Site n N → A) :
    rahman2FermionHam α β c cDag = fermionHamiltonian (rahman2Ham α β) c cDag := (rfl)

/-- Momentum-space annihilator `ĉ_m = ∑ x, Φ_m(x) c_x` for the Type (2) fermion system. -/
def rahman2ModeAnnihilate {n N : ℕ} {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (α β : Fin n → ℝ) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i)
    (c : Site n N → A) (m : Site n N) : A :=
  modeAnnihilate (fun m x ↦ rahman2Phi α β hα_inj hβ0 x m) c m

/-- Unfolding lemma for `rahman2ModeAnnihilate`. -/
theorem rahman2ModeAnnihilate_def {n N : ℕ} {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (α β : Fin n → ℝ) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i)
    (c : Site n N → A) (m : Site n N) :
    rahman2ModeAnnihilate α β hα_inj hβ0 c m =
      modeAnnihilate (fun m x ↦ rahman2Phi α β hα_inj hβ0 x m) c m := by rfl

/-- Momentum-space creator `ĉ_m† = ∑ x, Φ_m(x) c_x†` for the Type (2) fermion system. -/
def rahman2ModeCreate {n N : ℕ} {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (α β : Fin n → ℝ) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i)
    (cDag : Site n N → A) (m : Site n N) : A :=
  modeCreate (fun m x ↦ rahman2Phi α β hα_inj hβ0 x m) cDag m

/-- Unfolding lemma for `rahman2ModeCreate`. -/
theorem rahman2ModeCreate_def {n N : ℕ} {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (α β : Fin n → ℝ) (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i)
    (cDag : Site n N → A) (m : Site n N) :
    rahman2ModeCreate α β hα_inj hβ0 cDag m =
      modeCreate (fun m x ↦ rahman2Phi α β hα_inj hβ0 x m) cDag m := by rfl

/-- Inverse mode expansion `∑ m, Φ_m(x) ĉ_m = c_x`. -/
theorem rahman2ModeAnnihilate_inversion {n N : ℕ} {A : Type*} [AddCommGroup A] [Module ℝ A]
    {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (c : Site n N → A) (x : Site n N) :
    ∑ m : Site n N,
        rahman2Phi α β hα_inj hβ0 x m • rahman2ModeAnnihilate α β hα_inj hβ0 c m =
      c x :=
  modeAnnihilate_inversion (rahman2Phi_complete hα1 hα_inj hβ0) c x

/-- Equivalence between position and momentum annihilator expansions. -/
theorem rahman2ModeAnnihilate_iff_inversion {n N : ℕ} {A : Type*} [AddCommGroup A]
    [Module ℝ A] {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1)
    (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (c cHat : Site n N → A) :
    (∀ m, cHat m = rahman2ModeAnnihilate α β hα_inj hβ0 c m) ↔
      (∀ x, c x = ∑ m, rahman2Phi α β hα_inj hβ0 x m • cHat m) := by
  constructor
  · intro h x
    simp_rw [h, rahman2ModeAnnihilate_inversion hα1 hα_inj hβ0]
  · intro h m
    rw [rahman2ModeAnnihilate_def, modeAnnihilate_def]
    simp_rw [h, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, rahman2Phi_orthonormal hα1 hα_inj hβ0 m, ite_smul, one_smul,
      zero_smul]
    simp

/-- Inverse mode expansion `∑ m, Φ_m(x) ĉ_m† = c_x†`. -/
theorem rahman2ModeCreate_inversion {n N : ℕ} {A : Type*} [AddCommGroup A] [Module ℝ A]
    {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (cDag : Site n N → A) (x : Site n N) :
    ∑ m : Site n N,
        rahman2Phi α β hα_inj hβ0 x m • rahman2ModeCreate α β hα_inj hβ0 cDag m =
      cDag x :=
  modeCreate_inversion (rahman2Phi_complete hα1 hα_inj hβ0) cDag x

/-- Equivalence between position and momentum creator expansions. -/
theorem rahman2ModeCreate_iff_inversion {n N : ℕ} {A : Type*} [AddCommGroup A] [Module ℝ A]
    {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (cDag cDagHat : Site n N → A) :
    (∀ m, cDagHat m = rahman2ModeCreate α β hα_inj hβ0 cDag m) ↔
      (∀ x, cDag x = ∑ m, rahman2Phi α β hα_inj hβ0 x m • cDagHat m) := by
  constructor
  · intro h x
    simp_rw [h, rahman2ModeCreate_inversion hα1 hα_inj hβ0]
  · intro h m
    rw [rahman2ModeCreate_def, modeCreate_def]
    simp_rw [h, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, rahman2Phi_orthonormal hα1 hα_inj hβ0 m, ite_smul, one_smul,
      zero_smul]
    simp

/-- Canonical anticommutation relations for the momentum-space Type (2) Rahman modes. -/
theorem isCarFamily_rahman2Mode {n N : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) {c cDag : Site n N → A} (hcar : IsCarFamily c cDag) :
    IsCarFamily (rahman2ModeAnnihilate α β hα_inj hβ0 c)
      (rahman2ModeCreate α β hα_inj hβ0 cDag) :=
  isCarFamily_mode hcar (rahman2Phi_orthonormal hα1 hα_inj hβ0)

/-- Diagonalization `H_f^(2) = ∑ m, E(m) ĉ_m† ĉ_m` in momentum-space modes. -/
theorem rahman2FermionHam_diag {n N : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (c cDag : Site n N → A) :
    rahman2FermionHam α β c cDag =
      ∑ m : Site n N, rahman2Energy hα_inj hβ0 m •
        (rahman2ModeCreate α β hα_inj hβ0 cDag m *
          rahman2ModeAnnihilate α β hα_inj hβ0 c m) :=
  fermionHamiltonian_diag (rahman2Phi_complete hα1 hα_inj hβ0)
    (rahman2Ham_phi_eig hα1 hα_inj hβ0) c cDag

/-- Commutator `[H_f^(2), ĉ_m†] = E(m) ĉ_m†`. -/
theorem rahman2FermionHam_comm_create {n N : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) {c cDag : Site n N → A} (hcar : IsCarFamily c cDag) (m : Site n N) :
    rahman2FermionHam α β c cDag * rahman2ModeCreate α β hα_inj hβ0 cDag m -
        rahman2ModeCreate α β hα_inj hβ0 cDag m * rahman2FermionHam α β c cDag =
      rahman2Energy hα_inj hβ0 m • rahman2ModeCreate α β hα_inj hβ0 cDag m :=
  fermionHamiltonian_comm_create hcar (rahman2Phi_complete hα1 hα_inj hβ0)
    (rahman2Ham_phi_eig hα1 hα_inj hβ0) m

/-- Commutator `[H_f^(2), ĉ_m] = -E(m) ĉ_m`. -/
theorem rahman2FermionHam_comm_annihilate {n N : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) {c cDag : Site n N → A} (hcar : IsCarFamily c cDag) (m : Site n N) :
    rahman2FermionHam α β c cDag * rahman2ModeAnnihilate α β hα_inj hβ0 c m -
        rahman2ModeAnnihilate α β hα_inj hβ0 c m * rahman2FermionHam α β c cDag =
      -(rahman2Energy hα_inj hβ0 m) • rahman2ModeAnnihilate α β hα_inj hβ0 c m :=
  fermionHamiltonian_comm_annihilate hcar (rahman2Phi_complete hα1 hα_inj hβ0)
    (rahman2Ham_phi_eig hα1 hα_inj hβ0) m

private lemma isCarFamily_finiteFock_site {n N : ℕ} [LinearOrder (Site n N)] :
    IsCarFamily (finiteFockAnnihilate (I := Site n N)) (finiteFockCreate (I := Site n N)) := by
  have h := @isCarFamily_finiteFock (Site n N) (instFintypeSite n N) ‹_›
  convert h

/-- Concrete `FiniteFockSpace` Type (2) Rahman fermion Hamiltonian parameterized by an order
on `Site n N`. -/
def rahman2FiniteFockHam {n N : ℕ} [LinearOrder (Site n N)] (α β : Fin n → ℝ) :
    FiniteFockSpace (Site n N) →L[ℝ] FiniteFockSpace (Site n N) :=
  rahman2FermionHam α β (finiteFockAnnihilate (I := Site n N))
    (finiteFockCreate (I := Site n N))

/-- Unfolding lemma for `rahman2FiniteFockHam`. -/
theorem rahman2FiniteFockHam_def {n N : ℕ} [LinearOrder (Site n N)] (α β : Fin n → ℝ) :
    rahman2FiniteFockHam α β =
      rahman2FermionHam α β (finiteFockAnnihilate (I := Site n N))
        (finiteFockCreate (I := Site n N)) := (rfl)

/-- Self-adjointness of `rahman2FiniteFockHam α β` on `FiniteFockSpace (Site n N)`. -/
theorem isSelfAdjoint_rahman2FiniteFockHam {n N : ℕ} [LinearOrder (Site n N)]
    {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1) (hβ0 : ∀ i, 0 < β i) :
    IsSelfAdjoint (rahman2FiniteFockHam (N := N) α β) := by
  rw [rahman2FiniteFockHam_def, rahman2FermionHam_def]
  exact isSelfAdjoint_finiteFockHamiltonian (I := Site n N) (rahman2Ham_symm hα1 hβ0)

/-- CAR for the concrete `FiniteFockSpace` momentum-space Type (2) Rahman modes. -/
theorem isCarFamily_rahman2FiniteFockMode {n N : ℕ} [LinearOrder (Site n N)]
    {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) :
    IsCarFamily
      (rahman2ModeAnnihilate α β hα_inj hβ0 (finiteFockAnnihilate (I := Site n N)))
      (rahman2ModeCreate α β hα_inj hβ0 (finiteFockCreate (I := Site n N))) :=
  isCarFamily_rahman2Mode hα1 hα_inj hβ0 isCarFamily_finiteFock_site

/-- Adjoint relation from concrete `FiniteFockSpace` Type (2) mode creators to annihilators. -/
theorem rahman2FiniteFockModeCreate_adjoint {n N : ℕ} [LinearOrder (Site n N)]
    {α β : Fin n → ℝ} (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (m : Site n N) :
    ContinuousLinearMap.adjoint
        (rahman2ModeCreate α β hα_inj hβ0 (finiteFockCreate (I := Site n N)) m) =
      rahman2ModeAnnihilate α β hα_inj hβ0 (finiteFockAnnihilate (I := Site n N)) m := by
  simp only [rahman2ModeCreate_def, rahman2ModeAnnihilate_def, modeCreate_def,
    modeAnnihilate_def, map_sum, map_smul, finiteFockCreate_adjoint]

/-- Adjoint relation from concrete `FiniteFockSpace` Type (2) mode annihilators to creators. -/
theorem rahman2FiniteFockModeAnnihilate_adjoint {n N : ℕ} [LinearOrder (Site n N)]
    {α β : Fin n → ℝ} (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i) (m : Site n N) :
    ContinuousLinearMap.adjoint
        (rahman2ModeAnnihilate α β hα_inj hβ0 (finiteFockAnnihilate (I := Site n N)) m) =
      rahman2ModeCreate α β hα_inj hβ0 (finiteFockCreate (I := Site n N)) m := by
  rw [← rahman2FiniteFockModeCreate_adjoint hα_inj hβ0 m, ContinuousLinearMap.adjoint_adjoint]

/-- Diagonalization of `rahman2FiniteFockHam α β` on `FiniteFockSpace (Site n N)`. -/
theorem rahman2FiniteFockHam_diag {n N : ℕ} [LinearOrder (Site n N)]
    {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) :
    rahman2FiniteFockHam α β =
      ∑ m : Site n N, rahman2Energy hα_inj hβ0 m •
        (rahman2ModeCreate α β hα_inj hβ0 (finiteFockCreate (I := Site n N)) m *
          rahman2ModeAnnihilate α β hα_inj hβ0 (finiteFockAnnihilate (I := Site n N)) m) :=
  rahman2FermionHam_diag hα1 hα_inj hβ0 (finiteFockAnnihilate (I := Site n N))
    (finiteFockCreate (I := Site n N))

/-- Concrete `FiniteFockSpace` creation commutator `[H_f^(2), ĉ_m†] = E(m) ĉ_m†`. -/
theorem rahman2FiniteFockHam_comm_create {n N : ℕ} [LinearOrder (Site n N)]
    {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (m : Site n N) :
    rahman2FiniteFockHam α β *
          rahman2ModeCreate α β hα_inj hβ0 (finiteFockCreate (I := Site n N)) m -
        rahman2ModeCreate α β hα_inj hβ0 (finiteFockCreate (I := Site n N)) m *
          rahman2FiniteFockHam α β =
      rahman2Energy hα_inj hβ0 m •
        rahman2ModeCreate α β hα_inj hβ0 (finiteFockCreate (I := Site n N)) m :=
  rahman2FermionHam_comm_create hα1 hα_inj hβ0 isCarFamily_finiteFock_site m

/-- Concrete `FiniteFockSpace` annihilation commutator `[H_f^(2), ĉ_m] = -E(m) ĉ_m`. -/
theorem rahman2FiniteFockHam_comm_annihilate {n N : ℕ} [LinearOrder (Site n N)]
    {α β : Fin n → ℝ} (hα1 : ∀ i, α i < 1) (hα_inj : Function.Injective α)
    (hβ0 : ∀ i, 0 < β i) (m : Site n N) :
    rahman2FiniteFockHam α β *
          rahman2ModeAnnihilate α β hα_inj hβ0 (finiteFockAnnihilate (I := Site n N)) m -
        rahman2ModeAnnihilate α β hα_inj hβ0 (finiteFockAnnihilate (I := Site n N)) m *
          rahman2FiniteFockHam α β =
      -(rahman2Energy hα_inj hβ0 m) •
        rahman2ModeAnnihilate α β hα_inj hβ0 (finiteFockAnnihilate (I := Site n N)) m :=
  rahman2FermionHam_comm_annihilate hα1 hα_inj hβ0 isCarFamily_finiteFock_site m

/-- Non-vacuity witness instantiating `2 ≤ n`, `n < N`, injective `α ∈ (0, 1)`, positive `β`
with `∑ β < 1`, a `LinearOrder (Site 2 3)` instance, self-adjointness, CAR, and the creation
commutator on `FiniteFockSpace (Site 2 3)`. -/
theorem rahman2_standing_witness :
    ∃ (n N : ℕ) (α β : Fin n → ℝ)
      (hα_inj : Function.Injective α) (hβ0 : ∀ i, 0 < β i),
      2 ≤ n ∧ n < N ∧ (∀ i, 0 < α i) ∧ (∀ i, α i < 1) ∧ StrictMono α ∧ ∑ i, β i < 1 ∧
      ∃ (inst : LinearOrder (Site n N)),
        Nonempty (FiniteFockSpace (Site n N)) ∧
        IsSelfAdjoint (@rahman2FiniteFockHam n N inst α β) ∧
        IsCarFamily
          (rahman2ModeAnnihilate α β hα_inj hβ0
            (@finiteFockAnnihilate (Site n N) (instFintypeSite n N) inst))
          (rahman2ModeCreate α β hα_inj hβ0
            (@finiteFockCreate (Site n N) (instFintypeSite n N) inst)) ∧
        (∀ m : Site n N,
          @rahman2FiniteFockHam n N inst α β *
              rahman2ModeCreate α β hα_inj hβ0
                (@finiteFockCreate (Site n N) (instFintypeSite n N) inst) m -
            rahman2ModeCreate α β hα_inj hβ0
                (@finiteFockCreate (Site n N) (instFintypeSite n N) inst) m *
              @rahman2FiniteFockHam n N inst α β =
            rahman2Energy hα_inj hβ0 m •
              rahman2ModeCreate α β hα_inj hβ0
                (@finiteFockCreate (Site n N) (instFintypeSite n N) inst) m) := by
  let α : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 4 : ℝ) else 1 / 2
  let β : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 3 : ℝ) else 2 / 5
  obtain ⟨hα0, hα1, hα_mono, hβ0, hβsum⟩ := rahman2_fin2_standing_params (α := α) (β := β)
    (by norm_num [α]) (by norm_num [α]) (by norm_num [α])
    (by norm_num [β]) (by norm_num [β]) (by norm_num [β])
  let instOrd : LinearOrder (Site 2 3) :=
    LinearOrder.lift' (Fintype.equivFin (Site 2 3)) (Fintype.equivFin (Site 2 3)).injective
  refine ⟨2, 3, α, β, hα_mono.injective, hβ0, by decide, by decide, hα0, hα1, hα_mono,
    hβsum, instOrd, ⟨0⟩, @isSelfAdjoint_rahman2FiniteFockHam 2 3 instOrd α β hα1 hβ0,
    @isCarFamily_rahman2FiniteFockMode 2 3 instOrd α β hα1 hα_mono.injective hβ0,
    @rahman2FiniteFockHam_comm_create 2 3 instOrd α β hα1 hα_mono.injective hβ0⟩

end

end

end Papers.arxiv_2502_05455

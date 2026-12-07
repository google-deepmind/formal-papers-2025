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

public import Papers.arxiv_2502_05455.AomotoGelfand
public import Papers.arxiv_2502_05455.RankOneSecular
public import Papers.arxiv_2502_05455.FermionAlgebra
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Multivariate Krawtchouk Polynomials and Exactly Solvable Multi-Krawtchouk Fermions

Formalizes the multivariate Krawtchouk orthogonal polynomials, nearest-neighbor symmetric lattice
Hamiltonian, spectral decomposition, dual multinomial orthogonality, and exactly solvable
spinless fermion systems on the finite simplex lattice `Site n N`.

## Main declarations

* `krawtchoukEta`, `krawtchoukEta0`, `krawtchoukWeight`: multinomial probability parameters and
  weight distribution, bridged to `TauCeti.Probability.multinomialWeightReal`.
* `krawtchoukF`, `krawtchoukLam`, `krawtchoukEnergy`, `krawtchoukU`, `krawtchoukPoly`: rank-one
  secular eigenvalue problem, linear spectrum, parameter matrix, and terminating Aomoto–Gelfand
  multivariate Krawtchouk polynomials.
* `krawtchoukBirth`, `krawtchoukDeath`, `krawtchoukHam`, `krawtchoukHam_mul_sqrt_poly`: birth and
  death rates, symmetric nearest-neighbor lattice Hamiltonian, and polynomial eigenrelation.
* `krawtchoukPBar`, `krawtchoukDualWeight`, `krawtchoukPhi`, `krawtchoukPoly_orthogonality`,
  `krawtchoukPhi_orthonormal`, `krawtchoukPhi_complete`: dual parameters, orthogonality, and
  orthonormal eigenvector basis.
* `krawtchoukFermionHam`, `krawtchoukModeAnnihilate`, `krawtchoukModeCreate`,
  `isCarFamily_krawtchoukMode`, `krawtchoukFermionHam_diag`, `krawtchoukFiniteFockHam`,
  `krawtchouk_standing_witness`: abstract CAR algebra diagonalization and concrete
  `FiniteFockSpace` realization.

## Source correspondence

Formalizes Section 2.1–2.2 (`lines 187–362`, equations `(2.1)`–`(2.19)` and `(I.3.13)`–`(I.3.18)`)
of `arXiv:2502.05455v2`.
-/

namespace Papers.arxiv_2502_05455

open scoped Matrix

public section

noncomputable section

/-! ### 1. Standing Parameters, Multinomial Probabilities, and Lattice Weights -/

private lemma one_add_sum_pos {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) :
    0 < 1 + ∑ j, p j := by
  have hsum : 0 ≤ ∑ j, p j := Finset.sum_nonneg fun j _ ↦ (hp j).le
  linarith

/-- Normalized multinomial probability coordinate `pᵢ / (1 + ∑ j, pⱼ)`. -/
def krawtchoukEta {n : ℕ} (p : Fin n → ℝ) (i : Fin n) : ℝ :=
  p i / (1 + ∑ j, p j)

/-- Unfolding lemma for `krawtchoukEta`. -/
theorem krawtchoukEta_def {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    krawtchoukEta p i = p i / (1 + ∑ j, p j) := (rfl)

/-- Complementary multinomial probability coordinate `1 / (1 + ∑ j, pⱼ)`. -/
def krawtchoukEta0 {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  1 / (1 + ∑ j, p j)

/-- Unfolding lemma for `krawtchoukEta0`. -/
theorem krawtchoukEta0_def {n : ℕ} (p : Fin n → ℝ) :
    krawtchoukEta0 p = 1 / (1 + ∑ j, p j) := (rfl)

/-- Positivity of `krawtchoukEta p i` when all parameters `p` are positive. -/
theorem krawtchoukEta_pos {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (i : Fin n) :
    0 < krawtchoukEta p i :=
  div_pos (hp i) (one_add_sum_pos hp)

/-- Positivity of `krawtchoukEta0 p` when all parameters `p` are positive. -/
theorem krawtchoukEta0_pos {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) :
    0 < krawtchoukEta0 p :=
  div_pos zero_lt_one (one_add_sum_pos hp)

/-- Total probability identity `η₀ + ∑ i, ηᵢ = 1`. -/
theorem krawtchoukEta0_add_sum_krawtchoukEta {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) :
    krawtchoukEta0 p + ∑ i, krawtchoukEta p i = 1 := by
  have hden : 1 + ∑ j, p j ≠ 0 := (one_add_sum_pos hp).ne'
  simp only [krawtchoukEta0_def, krawtchoukEta_def, ← Finset.sum_div, ← add_div]
  exact div_self hden

/-- Complementary probability identity `1 - ∑ i, ηᵢ = η₀`. -/
theorem one_sub_sum_krawtchoukEta {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) :
    1 - ∑ i, krawtchoukEta p i = krawtchoukEta0 p := by
  linarith [krawtchoukEta0_add_sum_krawtchoukEta hp]

/-- Strict sub-normalization `∑ i, ηᵢ < 1` of the reduced probability vector. -/
theorem sum_krawtchoukEta_lt_one {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) :
    ∑ i, krawtchoukEta p i < 1 := by
  linarith [krawtchoukEta0_pos hp, one_sub_sum_krawtchoukEta hp]

/-- Multinomial orthogonality weight `W(x, N, η)` on `Site n N`. -/
def krawtchoukWeight {n : ℕ} (N : ℕ) (p : Fin n → ℝ) (x : Site n N) : ℝ :=
  multinomialDist (krawtchoukEta p) x

/-- Unfolding lemma for `krawtchoukWeight`. -/
theorem krawtchoukWeight_def {n : ℕ} (N : ℕ) (p : Fin n → ℝ) (x : Site n N) :
    krawtchoukWeight N p x = multinomialDist (krawtchoukEta p) x := by rfl

/-- Explicit product form of `krawtchoukWeight` in terms of `krawtchoukEta0` and `krawtchoukEta`. -/
theorem krawtchoukWeight_eq {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (x : Site n N) :
    krawtchoukWeight N p x =
      (siteMultiChoose x : ℝ) * krawtchoukEta0 p ^ (N - ∑ i, x.val i) *
        ∏ i, krawtchoukEta p i ^ x.val i := by
  rw [krawtchoukWeight_def, multinomialDist_def (krawtchoukEta p) x, one_sub_sum_krawtchoukEta hp]

/-- Bridge between `krawtchoukWeight` and `TauCeti.Probability.multinomialWeightReal`. -/
theorem krawtchoukWeight_eq_tauCeti {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (x : Site n N) :
    krawtchoukWeight N p x =
      TauCeti.Probability.multinomialWeightReal
        (Fin.snoc (fun i ↦ (⟨krawtchoukEta p i, (krawtchoukEta_pos hp i).le⟩ : NNReal))
          ⟨krawtchoukEta0 p, (krawtchoukEta0_pos hp).le⟩)
        (siteToSimplexCount x) := by
  rw [krawtchoukWeight_def, multinomialDist_eq_tauCeti (krawtchoukEta p)
    (fun i ↦ (krawtchoukEta_pos hp i).le) (sum_krawtchoukEta_lt_one hp).le x]
  have hlast :
      (⟨1 - ∑ i, krawtchoukEta p i, sub_nonneg.2 (sum_krawtchoukEta_lt_one hp).le⟩ : NNReal) =
        ⟨krawtchoukEta0 p, (krawtchoukEta0_pos hp).le⟩ :=
    Subtype.ext (one_sub_sum_krawtchoukEta hp)
  exact congrArg
    (fun a : NNReal ↦ TauCeti.Probability.multinomialWeightReal
      (Fin.snoc (α := fun _ ↦ NNReal)
        (fun i ↦ (⟨krawtchoukEta p i, (krawtchoukEta_pos hp i).le⟩ : NNReal)) a)
      (siteToSimplexCount x))
    hlast

/-- Positivity of `krawtchoukWeight` on every lattice point when `p > 0`. -/
theorem krawtchoukWeight_pos {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (x : Site n N) :
    0 < krawtchoukWeight N p x :=
  multinomialDist_pos (krawtchoukEta_pos hp) (sum_krawtchoukEta_lt_one hp) x

/-- Normalization `∑ x : Site n N, krawtchoukWeight N p x = 1`. -/
theorem sum_krawtchoukWeight_eq_one {n N : ℕ} (p : Fin n → ℝ) :
    ∑ x : Site n N, krawtchoukWeight N p x = 1 :=
  sum_multinomialDist_eq_one (krawtchoukEta p)

/-! ### 2. Matrix `F(p)`, Eigenvalues `λⱼ`, Energy `E(m)`, `uᵢⱼ`, and Polynomials `P_m(x)` -/

/-- Positive definite symmetric rank-one perturbation matrix `F(p)ᵢⱼ = 1 + pᵢ⁻¹ δᵢⱼ`. -/
def krawtchoukF {n : ℕ} (p : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ (p i)⁻¹) + Matrix.vecMulVec 1 1

/-- Unfolding lemma for `krawtchoukF`. -/
theorem krawtchoukF_def {n : ℕ} (p : Fin n → ℝ) :
    krawtchoukF p = Matrix.diagonal (fun i ↦ (p i)⁻¹) + Matrix.vecMulVec 1 1 := (rfl)

/-- Entrywise formula for `krawtchoukF`. -/
theorem krawtchoukF_apply {n : ℕ} (p : Fin n → ℝ) (i j : Fin n) :
    krawtchoukF p i j = 1 + if i = j then (p i)⁻¹ else 0 := by
  simp [krawtchoukF_def, Matrix.diagonal_apply, add_comm]

/-- Symmetry `(krawtchoukF p)ᵀ = krawtchoukF p`. -/
theorem krawtchoukF_transpose {n : ℕ} (p : Fin n → ℝ) : (krawtchoukF p)ᵀ = krawtchoukF p := by
  ext i j
  simp only [Matrix.transpose_apply, krawtchoukF_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij]

/-- Sorted interlacing eigenvalues `λⱼ` of `F(p)`. -/
def krawtchoukLam {n : ℕ} {p : Fin n → ℝ} (_hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (j : Fin n) : ℝ :=
  rankOneAddSortedEig (inv_injective.comp hp_inj) (fun _ ↦ zero_lt_one) j

/-- Unfolding lemma for `krawtchoukLam`. -/
theorem krawtchoukLam_def {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (j : Fin n) :
    krawtchoukLam hp hp_inj j =
      rankOneAddSortedEig (inv_injective.comp hp_inj) (fun _ ↦ zero_lt_one) j := (rfl)

/-- Strict monotonicity of the eigenvalues `krawtchoukLam`. -/
theorem krawtchoukLam_strictMono {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) : StrictMono (krawtchoukLam hp hp_inj) :=
  rankOneAddSortedEig_strictMono (inv_injective.comp hp_inj) (fun _ ↦ zero_lt_one)

/-- Strict positivity `0 < λⱼ` of every eigenvalue of `F(p)`. -/
theorem krawtchoukLam_pos {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (j : Fin n) : 0 < krawtchoukLam hp hp_inj j :=
  rankOneAddSortedEig_pos_of_pos (inv_injective.comp hp_inj) (fun _ ↦ zero_lt_one)
    (fun k ↦ inv_pos.2 (hp k)) j

/-- Every eigenvalue `λⱼ` avoids all diagonal poles `pᵢ⁻¹`. -/
theorem krawtchoukLam_ne_pole {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (i j : Fin n) :
    (p i)⁻¹ ≠ krawtchoukLam hp hp_inj j :=
  rankOneAddSortedEig_ne_pole (inv_injective.comp hp_inj) (fun _ ↦ zero_lt_one) j i

/-- Characteristic determinant characterization for `krawtchoukF p`. -/
theorem krawtchoukF_charDet_iff {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (μ : ℝ) :
    (μ • (1 : Matrix (Fin n) (Fin n) ℝ) - krawtchoukF p).det = 0 ↔
      ∃ j, μ = krawtchoukLam hp hp_inj j := by
  rw [krawtchoukF_def]
  exact rankOneAddSortedEig_charDet_iff (inv_injective.comp hp_inj) (fun _ ↦ zero_lt_one)
    (a := 1) (b := 1) (fun _ ↦ one_mul 1) μ

/-- Secular equation `∑ i, 1 / (λⱼ - pᵢ⁻¹) = 1` for `krawtchoukLam`. -/
theorem krawtchoukLam_secular {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (j : Fin n) :
    ∑ i, 1 / (krawtchoukLam hp hp_inj j - (p i)⁻¹) = 1 := by
  simpa [krawtchoukLam_def, Matrix.addRationalSecular_def] using
    rankOneAddSortedEig_secular (inv_injective.comp hp_inj) (fun _ ↦ zero_lt_one) j

/-- Linear energy spectrum `E(m) = ∑ j, mⱼ λⱼ` on `Site n N`. -/
def krawtchoukEnergy {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (m : Site n N) : ℝ :=
  ∑ j, (m.val j : ℝ) * krawtchoukLam hp hp_inj j

/-- Unfolding lemma for `krawtchoukEnergy`. -/
theorem krawtchoukEnergy_def {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (m : Site n N) :
    krawtchoukEnergy hp hp_inj m = ∑ j, (m.val j : ℝ) * krawtchoukLam hp hp_inj j := by rfl

/-- Nonnegativity `0 ≤ E(m)` of the Krawtchouk energy spectrum. -/
theorem krawtchoukEnergy_nonneg {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (m : Site n N) : 0 ≤ krawtchoukEnergy hp hp_inj m :=
  Finset.sum_nonneg fun j _ ↦
    mul_nonneg (Nat.cast_nonneg (m.val j)) (krawtchoukLam_pos hp hp_inj j).le

/-- Ground-state energy `E(0) = 0`. -/
theorem krawtchoukEnergy_zero {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) : krawtchoukEnergy hp hp_inj (0 : Site n N) = 0 := by
  simp [krawtchoukEnergy_def, Site.zero_val]

/-- Strict positivity `0 < E(m)` for every nonzero excitation `m ≠ 0`. -/
theorem krawtchoukEnergy_pos_of_ne_zero {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) {m : Site n N} (hm : m ≠ 0) :
    0 < krawtchoukEnergy hp hp_inj m := by
  have hex : ∃ j : Fin n, m.val j ≠ 0 := by
    by_contra h
    apply hm
    ext j
    have hj : ¬ m.val j ≠ 0 := fun hne ↦ h ⟨j, hne⟩
    simp only [ne_eq, not_not] at hj
    exact hj
  obtain ⟨j₀, hj₀⟩ := hex
  have hterm : 0 < (m.val j₀ : ℝ) * krawtchoukLam hp hp_inj j₀ :=
    mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hj₀)) (krawtchoukLam_pos hp hp_inj j₀)
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (m.val j : ℝ) * krawtchoukLam hp hp_inj j :=
    fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (krawtchoukLam_pos hp hp_inj j).le
  exact Finset.sum_pos' hnonneg ⟨j₀, Finset.mem_univ j₀, hterm⟩

/-- Parameter matrix `uᵢⱼ = λⱼ / (λⱼ - pᵢ⁻¹)` entering the hypergeometric kernel. -/
def krawtchoukU {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (i j : Fin n) : ℝ :=
  krawtchoukLam hp hp_inj j / (krawtchoukLam hp hp_inj j - (p i)⁻¹)

/-- Unfolding lemma for `krawtchoukU`. -/
theorem krawtchoukU_def {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (i j : Fin n) :
    krawtchoukU p hp hp_inj i j =
      krawtchoukLam hp hp_inj j / (krawtchoukLam hp hp_inj j - (p i)⁻¹) := (rfl)

/-- Equivalent reciprocal form `uᵢⱼ = (1 - pᵢ⁻¹ λⱼ⁻¹)⁻¹`. -/
theorem krawtchoukU_eq_inv {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (i j : Fin n) :
    krawtchoukU p hp hp_inj i j = (1 - (p i)⁻¹ * (krawtchoukLam hp hp_inj j)⁻¹)⁻¹ := by
  have hlam : krawtchoukLam hp hp_inj j ≠ 0 := (krawtchoukLam_pos hp hp_inj j).ne'
  have hden : krawtchoukLam hp hp_inj j - (p i)⁻¹ ≠ 0 :=
    sub_ne_zero.2 (krawtchoukLam_ne_pole hp hp_inj i j).symm
  have hden' : 1 - (p i)⁻¹ * (krawtchoukLam hp hp_inj j)⁻¹ ≠ 0 := by
    intro h0
    apply hden
    have hmul : (1 - (p i)⁻¹ * (krawtchoukLam hp hp_inj j)⁻¹) * krawtchoukLam hp hp_inj j = 0 := by
      rw [h0, zero_mul]
    rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hlam, mul_one] at hmul
    exact hmul
  rw [krawtchoukU_def]
  field_simp [hlam, hden, hden']

/-- Column sum identity `∑ i, uᵢⱼ = λⱼ`. -/
theorem sum_krawtchoukU_col {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (j : Fin n) :
    ∑ i, krawtchoukU p hp hp_inj i j = krawtchoukLam hp hp_inj j := by
  simp only [krawtchoukU_def, div_eq_mul_inv, ← Finset.mul_sum]
  simpa [one_div] using congrArg (krawtchoukLam hp hp_inj j * ·)
    (krawtchoukLam_secular hp hp_inj j)

/-- Eigenvalue relation `pᵢ⁻¹ uᵢⱼ = -λⱼ (1 - uᵢⱼ)`. -/
theorem krawtchoukU_eig_rel {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (i j : Fin n) :
    (p i)⁻¹ * krawtchoukU p hp hp_inj i j =
      -(krawtchoukLam hp hp_inj j * (1 - krawtchoukU p hp hp_inj i j)) := by
  have hden : krawtchoukLam hp hp_inj j - (p i)⁻¹ ≠ 0 :=
    sub_ne_zero.2 (krawtchoukLam_ne_pole hp hp_inj i j).symm
  rw [krawtchoukU_def]
  field_simp [hden]
  ring

/-- Column `j` of `u` is a right eigenvector of `F(p)` with eigenvalue `λⱼ`. -/
theorem krawtchoukF_mulVec_krawtchoukU {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (j : Fin n) :
    krawtchoukF p *ᵥ (fun i ↦ krawtchoukU p hp hp_inj i j) =
      krawtchoukLam hp hp_inj j • (fun i ↦ krawtchoukU p hp hp_inj i j) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, krawtchoukF_apply, add_mul, one_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.smul_apply,
    smul_eq_mul, sum_krawtchoukU_col]
  have hrel := krawtchoukU_eig_rel p hp hp_inj i j
  linarith

/-- Multivariate Krawtchouk polynomial `P_m(x)` defined via terminating Aomoto–Gelfand sums. -/
def krawtchoukPoly {n : ℕ} (N : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (x m : Fin n → ℕ) : ℝ :=
  aomotoPolyFinite N (krawtchoukU p hp hp_inj) x m

/-- Unfolding lemma for `krawtchoukPoly`. -/
theorem krawtchoukPoly_def {n : ℕ} (N : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (x m : Fin n → ℕ) :
    krawtchoukPoly N p hp hp_inj x m = aomotoPolyFinite N (krawtchoukU p hp hp_inj) x m := (rfl)

/-- Constant normalization `P₀(x) = 1`. -/
theorem krawtchoukPoly_zero_right {n : ℕ} (N : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (x : Fin n → ℕ) :
    krawtchoukPoly N p hp hp_inj x 0 = 1 :=
  aomotoPolyFinite_zero_right N (krawtchoukU p hp hp_inj) x

/-- Constant normalization `P_m(0) = 1`. -/
theorem krawtchoukPoly_zero_left {n : ℕ} (N : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (m : Fin n → ℕ) :
    krawtchoukPoly N p hp hp_inj 0 m = 1 :=
  aomotoPolyFinite_zero_left N (krawtchoukU p hp hp_inj) m

/-! ### 3. Birth-and-Death Matrix `H` and Spectral Eigenrelation -/

/-- Birth transition rate `Bᵢ(x) = N - |x|` on `Site n N`. -/
def krawtchoukBirth {n : ℕ} (N : ℕ) (x : Site n N) : ℝ :=
  (N : ℝ) - ∑ i, (x.val i : ℝ)

/-- Unfolding lemma for `krawtchoukBirth`. -/
theorem krawtchoukBirth_def {n : ℕ} (N : ℕ) (x : Site n N) :
    krawtchoukBirth N x = (N : ℝ) - ∑ i, (x.val i : ℝ) := by rfl

/-- Nonnegativity of the birth rate `krawtchoukBirth N x`. -/
theorem krawtchoukBirth_nonneg {n : ℕ} (N : ℕ) (x : Site n N) : 0 ≤ krawtchoukBirth N x := by
  rw [krawtchoukBirth_def]
  have hle : (∑ i, (x.val i : ℝ)) ≤ (N : ℝ) := by
    exact_mod_cast x.sum_le
  linarith

/-- Death transition rate `Dᵢ(x) = pᵢ⁻¹ xᵢ` on `Site n N`. -/
def krawtchoukDeath {n N : ℕ} (p : Fin n → ℝ) (i : Fin n) (x : Site n N) : ℝ :=
  (p i)⁻¹ * (x.val i : ℝ)

/-- Unfolding lemma for `krawtchoukDeath`. -/
theorem krawtchoukDeath_def {n N : ℕ} (p : Fin n → ℝ) (i : Fin n) (x : Site n N) :
    krawtchoukDeath p i x = (p i)⁻¹ * (x.val i : ℝ) := by rfl

/-- Nonnegativity of the death rate `krawtchoukDeath p i x` when `p > 0`. -/
theorem krawtchoukDeath_nonneg {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (i : Fin n) (x : Site n N) : 0 ≤ krawtchoukDeath p i x :=
  mul_nonneg (inv_nonneg.2 (hp i).le) (Nat.cast_nonneg (x.val i))

/-- Symmetric nearest-neighbor lattice Hamiltonian `H(x, y)` on `Site n N`. -/
def krawtchoukHam {n N : ℕ} (p : Fin n → ℝ) (x y : Site n N) : ℝ :=
  ∑ j : Fin n,
    ((if x = y then krawtchoukBirth N x + krawtchoukDeath p j x else 0) -
     (if h : ∑ i, x.val i < N then
        if siteStepUp x j h = y then
          Real.sqrt (krawtchoukBirth N x * krawtchoukDeath p j (siteStepUp x j h))
        else 0
      else 0) -
     (if h : 0 < x.val j then
        if siteStepDown x j h = y then
          Real.sqrt (krawtchoukBirth N (siteStepDown x j h) * krawtchoukDeath p j x)
        else 0
      else 0))

/-- Unfolding lemma for `krawtchoukHam`. -/
theorem krawtchoukHam_def {n N : ℕ} (p : Fin n → ℝ) (x y : Site n N) :
    krawtchoukHam p x y =
      ∑ j : Fin n,
        ((if x = y then krawtchoukBirth N x + krawtchoukDeath p j x else 0) -
         (if h : ∑ i, x.val i < N then
            if siteStepUp x j h = y then
              Real.sqrt (krawtchoukBirth N x * krawtchoukDeath p j (siteStepUp x j h))
            else 0
          else 0) -
         (if h : 0 < x.val j then
            if siteStepDown x j h = y then
              Real.sqrt (krawtchoukBirth N (siteStepDown x j h) * krawtchoukDeath p j x)
            else 0
          else 0)) := (rfl)

private lemma krawtchoukHam_up_eq_down {n N : ℕ} (p : Fin n → ℝ) (x y : Site n N) (j : Fin n) :
    (if h : ∑ i, x.val i < N then
        if siteStepUp x j h = y then
          Real.sqrt (krawtchoukBirth N x * krawtchoukDeath p j (siteStepUp x j h))
        else 0
      else 0) =
    (if h : 0 < y.val j then
        if siteStepDown y j h = x then
          Real.sqrt (krawtchoukBirth N (siteStepDown y j h) * krawtchoukDeath p j y)
        else 0
      else 0) := by
  by_cases hx : ∑ i, x.val i < N <;> by_cases hy : 0 < y.val j
  · simp only [dite_eq_left hx, dite_eq_left hy]
    by_cases hxy : siteStepUp x j hx = y
    · have hyx : siteStepDown y j hy = x := by
        subst hxy
        exact siteStepDown_siteStepUp x j hx
      simp only [hxy, hyx, ↓reduceIte]
    · have hyx : siteStepDown y j hy ≠ x :=
        fun h ↦ hxy (by subst h; exact siteStepUp_siteStepDown y j hy)
      simp [hxy, hyx]
  · simp only [dite_eq_left hx, dite_eq_right hy]
    have hxy : siteStepUp x j hx ≠ y := fun h ↦ hy (by subst h; simp)
    simp [hxy]
  · simp only [dite_eq_right hx, dite_eq_left hy]
    have hyx : siteStepDown y j hy ≠ x := fun h ↦ by
      subst h
      have hsum := siteSum_siteStepDown y j hy
      have hle := y.sum_le
      exact hx (by omega)
    simp [hyx]
  · simp [dite_eq_right hx, dite_eq_right hy]

/-- Symmetry `H(x, y) = H(y, x)` of the Krawtchouk lattice Hamiltonian. -/
theorem krawtchoukHam_symm {n N : ℕ} (p : Fin n → ℝ) (x y : Site n N) :
    krawtchoukHam p x y = krawtchoukHam p y x := by
  rw [krawtchoukHam_def, krawtchoukHam_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [krawtchoukHam_up_eq_down p x y j, krawtchoukHam_up_eq_down p y x j]
  by_cases hxy : x = y
  · subst hxy; ring
  · have hyx : y ≠ x := Ne.symm hxy
    simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hyx)]
    ring

private lemma krawtchoukWeight_stepUp_mul_death {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (x : Site n N) (j : Fin n) (hx : ∑ i, x.val i < N) :
    krawtchoukWeight N p (siteStepUp x j hx) * krawtchoukDeath p j (siteStepUp x j hx) =
      krawtchoukWeight N p x * krawtchoukBirth N x := by
  classical
  let y := siteStepUp x j hx
  have hy_sum : ∑ i, y.val i = (∑ i, x.val i) + 1 := siteSum_siteStepUp x j hx
  have hy_sub : N - ∑ i, x.val i = (N - ∑ i, y.val i) + 1 := by omega
  have hprod : (∏ i, krawtchoukEta p i ^ y.val i) =
      krawtchoukEta p j * ∏ i, krawtchoukEta p i ^ x.val i := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun i ↦ krawtchoukEta p i ^ x.val i) (Finset.mem_univ j)]
    have her : (∏ i ∈ Finset.univ.erase j, krawtchoukEta p i ^ y.val i) =
        ∏ i ∈ Finset.univ.erase j, krawtchoukEta p i ^ x.val i :=
      Finset.prod_congr rfl fun i hi ↦ by simp [y, Finset.ne_of_mem_erase hi]
    have hyj : y.val j = x.val j + 1 := by simp [y]
    rw [her, hyj, pow_succ']
    ring
  have hpj_ne : p j ≠ 0 := (hp j).ne'
  have heta_inv : (p j)⁻¹ * krawtchoukEta p j = krawtchoukEta0 p := by
    rw [krawtchoukEta_def, krawtchoukEta0_def]
    field_simp [hpj_ne]
  have hmult := siteMultiChoose_siteStepUp x j hx
  have hbirth : ((N - ∑ i, x.val i : ℕ) : ℝ) = krawtchoukBirth N x := by
    rw [Nat.cast_sub x.sum_le, krawtchoukBirth_def, Nat.cast_sum]
  have hdeath : krawtchoukDeath p j y = (p j)⁻¹ * ((x.val j + 1 : ℕ) : ℝ) := by
    simp [y, krawtchoukDeath_def]
  rw [krawtchoukWeight_eq hp y, krawtchoukWeight_eq hp x, hdeath, hprod]
  calc
    (siteMultiChoose y : ℝ) * krawtchoukEta0 p ^ (N - ∑ i, y.val i) *
        (krawtchoukEta p j * ∏ i, krawtchoukEta p i ^ x.val i) *
        ((p j)⁻¹ * ((x.val j + 1 : ℕ) : ℝ))
      = ((siteMultiChoose y : ℝ) * ((x.val j + 1 : ℕ) : ℝ)) *
          krawtchoukEta0 p ^ (N - ∑ i, y.val i) *
          ((p j)⁻¹ * krawtchoukEta p j) * ∏ i, krawtchoukEta p i ^ x.val i := by ring
    _ = ((siteMultiChoose x : ℝ) * krawtchoukBirth N x) *
          (krawtchoukEta0 p ^ (N - ∑ i, y.val i) * krawtchoukEta0 p) *
          ∏ i, krawtchoukEta p i ^ x.val i := by
        rw [hmult, hbirth, heta_inv]
        ring
    _ = ((siteMultiChoose x : ℝ) * krawtchoukEta0 p ^ (N - ∑ i, x.val i) *
          ∏ i, krawtchoukEta p i ^ x.val i) * krawtchoukBirth N x := by
        rw [hy_sub, pow_succ]
        ring

private lemma sqrt_up_mul_sqrt_weight {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (x : Site n N) (j : Fin n) (hx : ∑ i, x.val i < N) :
    Real.sqrt (krawtchoukBirth N x * krawtchoukDeath p j (siteStepUp x j hx)) *
        Real.sqrt (krawtchoukWeight N p (siteStepUp x j hx)) =
      krawtchoukBirth N x * Real.sqrt (krawtchoukWeight N p x) := by
  have hbd : 0 ≤ krawtchoukBirth N x * krawtchoukDeath p j (siteStepUp x j hx) :=
    mul_nonneg (krawtchoukBirth_nonneg N x) (krawtchoukDeath_nonneg hp j _)
  rw [← Real.sqrt_mul hbd, mul_assoc, mul_comm (krawtchoukDeath p j _),
    krawtchoukWeight_stepUp_mul_death hp x j hx, ← mul_assoc, mul_right_comm, ← sq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (krawtchoukBirth_nonneg N x)]

private lemma sqrt_down_mul_sqrt_weight {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (x : Site n N) (j : Fin n) (hx : 0 < x.val j) :
    Real.sqrt (krawtchoukBirth N (siteStepDown x j hx) * krawtchoukDeath p j x) *
        Real.sqrt (krawtchoukWeight N p (siteStepDown x j hx)) =
      krawtchoukDeath p j x * Real.sqrt (krawtchoukWeight N p x) := by
  let y := siteStepDown x j hx
  have hy_sum : ∑ i, y.val i < N := by
    have h1 := siteSum_siteStepDown x j hx
    have h2 := x.sum_le
    dsimp only [y]
    omega
  have hup := krawtchoukWeight_stepUp_mul_death hp y j hy_sum
  rw [siteStepUp_siteStepDown] at hup
  have hbd : 0 ≤ krawtchoukBirth N y * krawtchoukDeath p j x :=
    mul_nonneg (krawtchoukBirth_nonneg N y) (krawtchoukDeath_nonneg hp j x)
  rw [← Real.sqrt_mul hbd, mul_right_comm, mul_comm (krawtchoukBirth N y), ← hup,
    mul_comm (krawtchoukWeight N p x), mul_right_comm, ← sq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (krawtchoukDeath_nonneg hp j x)]

/-- Eigenvalue equation `∑ y, H(x, y) √W(y) P_m(y) = E(m) √W(x) P_m(x)`. -/
theorem krawtchoukHam_mul_sqrt_poly {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (x m : Site n N) :
    ∑ y : Site n N,
        krawtchoukHam p x y *
          (Real.sqrt (krawtchoukWeight N p y) * krawtchoukPoly N p hp hp_inj y.val m.val) =
      krawtchoukEnergy hp hp_inj m *
        (Real.sqrt (krawtchoukWeight N p x) * krawtchoukPoly N p hp hp_inj x.val m.val) := by
  let f : Site n N → ℝ := fun y ↦
    Real.sqrt (krawtchoukWeight N p y) * krawtchoukPoly N p hp hp_inj y.val m.val
  have hswap :
      (∑ y : Site n N, krawtchoukHam p x y * f y) =
        ∑ j : Fin n, ∑ y : Site n N,
          ((if x = y then krawtchoukBirth N x + krawtchoukDeath p j x else 0) * f y -
           (if h : ∑ i, x.val i < N then
              if siteStepUp x j h = y then
                Real.sqrt (krawtchoukBirth N x * krawtchoukDeath p j (siteStepUp x j h))
              else 0
            else 0) * f y -
           (if h : 0 < x.val j then
              if siteStepDown x j h = y then
                Real.sqrt (krawtchoukBirth N (siteStepDown x j h) * krawtchoukDeath p j x)
              else 0
            else 0) * f y) := by
    simp_rw [krawtchoukHam_def, Finset.sum_mul, sub_mul]
    exact Finset.sum_comm
  have hdiag : ∀ j : Fin n,
      (∑ y : Site n N, (if x = y then krawtchoukBirth N x + krawtchoukDeath p j x else 0) * f y) =
        (krawtchoukBirth N x + krawtchoukDeath p j x) * f x := by
    intro j
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      simp [Ne.symm hyx]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hup_sum : ∀ j : Fin n,
      (∑ y : Site n N,
        (if h : ∑ i, x.val i < N then
           if siteStepUp x j h = y then
             Real.sqrt (krawtchoukBirth N x * krawtchoukDeath p j (siteStepUp x j h))
           else 0
         else 0) * f y) =
      if h : ∑ i, x.val i < N then
        krawtchoukBirth N x * Real.sqrt (krawtchoukWeight N p x) *
          krawtchoukPoly N p hp hp_inj (siteStepUp x j h).val m.val
      else 0 := by
    intro j
    by_cases h : ∑ i, x.val i < N
    · simp only [dite_eq_left h]
      rw [Finset.sum_eq_single (siteStepUp x j h)]
      · simp only [↓reduceIte, f]
        rw [← mul_assoc, sqrt_up_mul_sqrt_weight hp x j h]
      · intro y _ hy
        simp [Ne.symm hy]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp [dite_eq_right h]
  have hdn_sum : ∀ j : Fin n,
      (∑ y : Site n N,
        (if h : 0 < x.val j then
           if siteStepDown x j h = y then
             Real.sqrt (krawtchoukBirth N (siteStepDown x j h) * krawtchoukDeath p j x)
           else 0
         else 0) * f y) =
      if h : 0 < x.val j then
        krawtchoukDeath p j x * Real.sqrt (krawtchoukWeight N p x) *
          krawtchoukPoly N p hp hp_inj (siteStepDown x j h).val m.val
      else 0 := by
    intro j
    by_cases h : 0 < x.val j
    · simp only [dite_eq_left h]
      rw [Finset.sum_eq_single (siteStepDown x j h)]
      · simp only [↓reduceIte, f]
        rw [← mul_assoc, sqrt_down_mul_sqrt_weight hp x j h]
      · intro y _ hy
        simp [Ne.symm hy]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp [dite_eq_right h]
  have hterm : ∀ j : Fin n,
      (∑ y : Site n N,
        ((if x = y then krawtchoukBirth N x + krawtchoukDeath p j x else 0) * f y -
         (if h : ∑ i, x.val i < N then
            if siteStepUp x j h = y then
              Real.sqrt (krawtchoukBirth N x * krawtchoukDeath p j (siteStepUp x j h))
            else 0
          else 0) * f y -
         (if h : 0 < x.val j then
            if siteStepDown x j h = y then
              Real.sqrt (krawtchoukBirth N (siteStepDown x j h) * krawtchoukDeath p j x)
            else 0
          else 0) * f y)) =
      Real.sqrt (krawtchoukWeight N p x) *
        ((if h : ∑ i, x.val i < N then
            ((N : ℝ) - ∑ i, x.val i) *
              (aomotoPolyFinite N (krawtchoukU p hp hp_inj) x.val m.val -
                aomotoPolyFinite N (krawtchoukU p hp hp_inj) (siteStepUp x j h).val m.val)
          else 0) +
         (if h : 0 < x.val j then
            (p j)⁻¹ * (x.val j : ℝ) *
              (aomotoPolyFinite N (krawtchoukU p hp hp_inj) x.val m.val -
                aomotoPolyFinite N (krawtchoukU p hp hp_inj) (siteStepDown x j h).val m.val)
          else 0)) := by
    intro j
    simp_rw [Finset.sum_sub_distrib, hdiag j, hup_sum j, hdn_sum j, f]
    have hB : krawtchoukBirth N x = (N : ℝ) - ∑ i, x.val i := by
      rw [krawtchoukBirth_def, Nat.cast_sum]
    have hD : krawtchoukDeath p j x = (p j)⁻¹ * (x.val j : ℝ) := krawtchoukDeath_def p j x
    by_cases h1 : ∑ i, x.val i < N <;> by_cases h2 : 0 < x.val j
    · simp only [dite_eq_left h1, dite_eq_left h2, krawtchoukPoly_def]
      rw [hB, hD]
      ring
    · have hx0 : x.val j = 0 := by omega
      have hD0 : krawtchoukDeath p j x = 0 := by simp [hD, hx0]
      simp only [dite_eq_left h1, dite_eq_right h2, krawtchoukPoly_def, hB, hD0]
      ring
    · have hsumN : ∑ i, x.val i = N := by
        have hle := x.sum_le
        omega
      have hB0 : krawtchoukBirth N x = 0 := by simp [hB, hsumN]
      simp only [dite_eq_right h1, dite_eq_left h2, krawtchoukPoly_def, hB0, hD]
      ring
    · have hx0 : x.val j = 0 := by omega
      have hsumN : ∑ i, x.val i = N := by
        have hle := x.sum_le
        omega
      have hB0 : krawtchoukBirth N x = 0 := by simp [hB, hsumN]
      have hD0 : krawtchoukDeath p j x = 0 := by simp [hD, hx0]
      simp only [dite_eq_right h1, dite_eq_right h2, hB0, hD0]
      ring
  change (∑ y : Site n N, krawtchoukHam p x y * f y) = _
  rw [hswap, Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum,
    aomotoPolyFinite_krawtchouk_eig (krawtchoukLam hp hp_inj) (fun i ↦ (p i)⁻¹)
      (krawtchoukU p hp hp_inj) (sum_krawtchoukU_col p hp hp_inj)
      (krawtchoukU_eig_rel p hp hp_inj) x m]
  rw [krawtchoukEnergy_def, krawtchoukPoly_def]
  ring

/-! ### 4. Dual Parameters, Orthogonality, and Completeness -/

/-- Dual parameter `p̄ⱼ = (∑ i, ηᵢ uᵢⱼ² - 1)⁻¹`. -/
def krawtchoukPBar {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (j : Fin n) : ℝ :=
  (∑ i, krawtchoukEta p i * krawtchoukU p hp hp_inj i j ^ 2 - 1)⁻¹

/-- Unfolding lemma for `krawtchoukPBar`. -/
theorem krawtchoukPBar_def {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (j : Fin n) :
    krawtchoukPBar p hp hp_inj j =
      (∑ i, krawtchoukEta p i * krawtchoukU p hp hp_inj i j ^ 2 - 1)⁻¹ := (rfl)

private lemma partial_frac_single {pi d lam : ℝ} (hpid : pi * d = 1) (hden : lam - d ≠ 0) :
    pi * (lam / (lam - d)) = pi + 1 / (lam - d) := by
  field_simp [hden]
  rw [← hpid]
  ring

private lemma partial_frac_pair {pi d lj lk : ℝ} (hpid : pi * d = 1) (hdj : lj - d ≠ 0)
    (hdk : lk - d ≠ 0) (hljk : lk - lj ≠ 0) :
    pi * (lj / (lj - d)) * (lk / (lk - d)) - pi =
      (lk / (lk - lj)) * (1 / (lj - d)) + (lj / (lj - lk)) * (1 / (lk - d)) := by
  rw [show lj - lk = -(lk - lj) by ring]
  field_simp [hdj, hdk, hljk]
  linear_combination (lk - lj) * (lj + lk - d) * hpid

private lemma partial_frac_sq {pi d lam : ℝ} (hpid : pi * d = 1) (hden : lam - d ≠ 0) :
    pi * (lam / (lam - d)) ^ 2 - pi - 1 / (lam - d) = lam / (lam - d) ^ 2 := by
  have hsq : (lam - d) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  field_simp [hden, hsq]
  linear_combination (2 * lam - d) * hpid

/-- Row-sum orthogonality `∑ i, ηᵢ uᵢⱼ = 1`. -/
theorem sum_krawtchoukEta_mul_krawtchoukU {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (j : Fin n) :
    ∑ i, krawtchoukEta p i * krawtchoukU p hp hp_inj i j = 1 := by
  have hterm : ∀ i, p i * krawtchoukU p hp hp_inj i j =
      p i + 1 / (krawtchoukLam hp hp_inj j - (p i)⁻¹) := by
    intro i
    have hpid : p i * (p i)⁻¹ = 1 := mul_inv_cancel₀ (hp i).ne'
    have hden : krawtchoukLam hp hp_inj j - (p i)⁻¹ ≠ 0 :=
      sub_ne_zero.2 (krawtchoukLam_ne_pole hp hp_inj i j).symm
    rw [krawtchoukU_def]
    exact partial_frac_single hpid hden
  have hsum : ∑ i, p i * krawtchoukU p hp hp_inj i j = 1 + ∑ i, p i := by
    simp_rw [hterm, Finset.sum_add_distrib, krawtchoukLam_secular]
    ring
  have hden : 1 + ∑ l, p l ≠ 0 := (one_add_sum_pos hp).ne'
  calc
    ∑ i, krawtchoukEta p i * krawtchoukU p hp hp_inj i j
      = (∑ i, p i * krawtchoukU p hp hp_inj i j) / (1 + ∑ l, p l) := by
        simp only [krawtchoukEta_def, div_mul_eq_mul_div, ← Finset.sum_div]
    _ = 1 := by rw [hsum, div_self hden]

/-- Weighted column orthogonality `∑ i, ηᵢ uᵢⱼ uᵢₖ = δⱼₖ p̄ⱼ⁻¹ + 1`. -/
theorem sum_krawtchoukEta_mul_krawtchoukU_mul {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (j k : Fin n) :
    ∑ i, krawtchoukEta p i * krawtchoukU p hp hp_inj i j * krawtchoukU p hp hp_inj i k =
      if j = k then 1 + (krawtchoukPBar p hp hp_inj j)⁻¹ else 1 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, krawtchoukPBar_def, inv_inv]
    have hsq : ∀ i, krawtchoukEta p i * krawtchoukU p hp hp_inj i j *
        krawtchoukU p hp hp_inj i j =
        krawtchoukEta p i * krawtchoukU p hp hp_inj i j ^ 2 := fun i ↦ by ring
    simp_rw [hsq]
    ring
  · simp only [hjk, ↓reduceIte]
    have hlam_ne : krawtchoukLam hp hp_inj k - krawtchoukLam hp hp_inj j ≠ 0 :=
      sub_ne_zero.2 ((krawtchoukLam_strictMono hp hp_inj).injective.ne (Ne.symm hjk))
    have hterm : ∀ i,
        p i * krawtchoukU p hp hp_inj i j * krawtchoukU p hp hp_inj i k - p i =
          (krawtchoukLam hp hp_inj k / (krawtchoukLam hp hp_inj k - krawtchoukLam hp hp_inj j)) *
              (1 / (krawtchoukLam hp hp_inj j - (p i)⁻¹)) +
            (krawtchoukLam hp hp_inj j / (krawtchoukLam hp hp_inj j - krawtchoukLam hp hp_inj k)) *
              (1 / (krawtchoukLam hp hp_inj k - (p i)⁻¹)) := by
      intro i
      have hpid : p i * (p i)⁻¹ = 1 := mul_inv_cancel₀ (hp i).ne'
      have hdj : krawtchoukLam hp hp_inj j - (p i)⁻¹ ≠ 0 :=
        sub_ne_zero.2 (krawtchoukLam_ne_pole hp hp_inj i j).symm
      have hdk : krawtchoukLam hp hp_inj k - (p i)⁻¹ ≠ 0 :=
        sub_ne_zero.2 (krawtchoukLam_ne_pole hp hp_inj i k).symm
      rw [krawtchoukU_def, krawtchoukU_def]
      exact partial_frac_pair hpid hdj hdk hlam_ne
    have hdiff :
        ∑ i, (p i * krawtchoukU p hp hp_inj i j * krawtchoukU p hp hp_inj i k - p i) = 1 := by
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, krawtchoukLam_secular, mul_one]
      rw [show krawtchoukLam hp hp_inj j - krawtchoukLam hp hp_inj k =
        -(krawtchoukLam hp hp_inj k - krawtchoukLam hp hp_inj j) by ring]
      field_simp [hlam_ne]
      ring
    have hsum : ∑ i, p i * krawtchoukU p hp hp_inj i j * krawtchoukU p hp hp_inj i k =
        1 + ∑ i, p i := by
      rw [Finset.sum_sub_distrib] at hdiff
      linarith
    have hden : 1 + ∑ l, p l ≠ 0 := (one_add_sum_pos hp).ne'
    calc
      ∑ i, krawtchoukEta p i * krawtchoukU p hp hp_inj i j * krawtchoukU p hp hp_inj i k
        = (∑ i, p i * krawtchoukU p hp hp_inj i j * krawtchoukU p hp hp_inj i k) /
            (1 + ∑ l, p l) := by
          simp only [krawtchoukEta_def, div_mul_eq_mul_div, ← Finset.sum_div]
      _ = 1 := by rw [hsum, div_self hden]

/-- Explicit closed form for `krawtchoukPBar` via eigenvector norm squared. -/
theorem krawtchoukPBar_eq {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (j : Fin n) :
    krawtchoukPBar p hp hp_inj j =
      (1 + ∑ i, p i) /
        (krawtchoukLam hp hp_inj j *
          ∑ l, 1 / (krawtchoukLam hp hp_inj j - (p l)⁻¹) ^ 2) := by
  have hterm : ∀ i,
      p i * krawtchoukU p hp hp_inj i j ^ 2 - p i - 1 / (krawtchoukLam hp hp_inj j - (p i)⁻¹) =
        krawtchoukLam hp hp_inj j / (krawtchoukLam hp hp_inj j - (p i)⁻¹) ^ 2 := by
    intro i
    have hpid : p i * (p i)⁻¹ = 1 := mul_inv_cancel₀ (hp i).ne'
    have hden : krawtchoukLam hp hp_inj j - (p i)⁻¹ ≠ 0 :=
      sub_ne_zero.2 (krawtchoukLam_ne_pole hp hp_inj i j).symm
    rw [krawtchoukU_def]
    exact partial_frac_sq hpid hden
  have hsum :
      ∑ i, p i * krawtchoukU p hp hp_inj i j ^ 2 - (1 + ∑ i, p i) =
        krawtchoukLam hp hp_inj j * ∑ l, 1 / (krawtchoukLam hp hp_inj j - (p l)⁻¹) ^ 2 := by
    have h1 :
        ∑ i, (p i * krawtchoukU p hp hp_inj i j ^ 2 - p i -
          1 / (krawtchoukLam hp hp_inj j - (p i)⁻¹)) =
          ∑ i, krawtchoukLam hp hp_inj j / (krawtchoukLam hp hp_inj j - (p i)⁻¹) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ hterm i
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, krawtchoukLam_secular] at h1
    have h2 :
        (∑ i, krawtchoukLam hp hp_inj j / (krawtchoukLam hp hp_inj j - (p i)⁻¹) ^ 2) =
          krawtchoukLam hp hp_inj j * ∑ l, 1 / (krawtchoukLam hp hp_inj j - (p l)⁻¹) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_one_div]
    linarith
  have hden : 1 + ∑ l, p l ≠ 0 := (one_add_sum_pos hp).ne'
  have hsub : ∑ i, krawtchoukEta p i * krawtchoukU p hp hp_inj i j ^ 2 - 1 =
      (krawtchoukLam hp hp_inj j * ∑ l, 1 / (krawtchoukLam hp hp_inj j - (p l)⁻¹) ^ 2) /
        (1 + ∑ l, p l) := by
    have hsplit : ∑ i, krawtchoukEta p i * krawtchoukU p hp hp_inj i j ^ 2 =
        (∑ i, p i * krawtchoukU p hp hp_inj i j ^ 2) / (1 + ∑ l, p l) := by
      simp only [krawtchoukEta_def, div_mul_eq_mul_div, ← Finset.sum_div]
    calc
      ∑ i, krawtchoukEta p i * krawtchoukU p hp hp_inj i j ^ 2 - 1
        = (∑ i, p i * krawtchoukU p hp hp_inj i j ^ 2) / (1 + ∑ l, p l) -
            (1 + ∑ l, p l) / (1 + ∑ l, p l) := by rw [hsplit, div_self hden]
      _ = (∑ i, p i * krawtchoukU p hp hp_inj i j ^ 2 - (1 + ∑ l, p l)) / (1 + ∑ l, p l) := by
          rw [sub_div]
      _ = (krawtchoukLam hp hp_inj j * ∑ l, 1 / (krawtchoukLam hp hp_inj j - (p l)⁻¹) ^ 2) /
            (1 + ∑ l, p l) := by rw [hsum]
  rw [krawtchoukPBar_def, hsub, inv_div]

/-- Strict positivity `0 < p̄ⱼ` of every dual parameter. -/
theorem krawtchoukPBar_pos {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (j : Fin n) : 0 < krawtchoukPBar p hp hp_inj j := by
  rw [krawtchoukPBar_eq hp hp_inj j]
  have hsum_pos : 0 < ∑ l, 1 / (krawtchoukLam hp hp_inj j - (p l)⁻¹) ^ 2 := by
    refine Finset.sum_pos (fun l _ ↦ ?_) ⟨j, Finset.mem_univ j⟩
    exact div_pos zero_lt_one (sq_pos_of_ne_zero
      (sub_ne_zero.2 (krawtchoukLam_ne_pole hp hp_inj l j).symm))
  exact div_pos (one_add_sum_pos hp) (mul_pos (krawtchoukLam_pos hp hp_inj j) hsum_pos)

/-- Dual parameter sum identity `∑ j, p̄ⱼ = ∑ i, pᵢ`. -/
theorem sum_krawtchoukPBar_eq {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) :
    ∑ j, krawtchoukPBar p hp hp_inj j = ∑ i, p i := by
  have hsm := rankOneAdd_sum_inv_eig_normSq (inv_injective.comp hp_inj)
    (fun _ ↦ zero_lt_one) (fun k ↦ inv_pos.2 (hp k))
  have hsimp : (∑ i, (1 : ℝ) / (Inv.inv ∘ p) i) = ∑ i, p i := by simp
  rw [hsimp] at hsm
  have hterm : ∀ j, krawtchoukPBar p hp hp_inj j =
      (1 + ∑ i, p i) * (krawtchoukLam hp hp_inj j *
        ∑ l, 1 / (krawtchoukLam hp hp_inj j - (p l)⁻¹) ^ 2)⁻¹ := by
    intro j
    rw [krawtchoukPBar_eq hp hp_inj j, div_eq_mul_inv]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsm' :
      (∑ j : Fin n, (krawtchoukLam hp hp_inj j *
        ∑ l, 1 / (krawtchoukLam hp hp_inj j - (p l)⁻¹) ^ 2)⁻¹) =
        (∑ i, p i) / (1 + ∑ i, p i) := by
    simpa [krawtchoukLam_def, one_div] using hsm
  rw [hsm']
  have hden : 1 + ∑ i, p i ≠ 0 := (one_add_sum_pos hp).ne'
  field_simp [hden]

/-- Dual multinomial weight `W̄(m, N, p̄) = \binom{N}{m} ∏ j, p̄ⱼ ^ mⱼ`. -/
def krawtchoukDualWeight {n : ℕ} (N : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (m : Site n N) : ℝ :=
  multiChooseWeight (krawtchoukPBar p hp hp_inj) m

/-- Unfolding lemma for `krawtchoukDualWeight`. -/
theorem krawtchoukDualWeight_def {n : ℕ} (N : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (m : Site n N) :
    krawtchoukDualWeight N p hp hp_inj m =
      multiChooseWeight (krawtchoukPBar p hp hp_inj) m := by rfl

/-- Positivity of `krawtchoukDualWeight` on every lattice point. -/
theorem krawtchoukDualWeight_pos {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (m : Site n N) :
    0 < krawtchoukDualWeight N p hp hp_inj m :=
  multiChooseWeight_pos (krawtchoukPBar_pos hp hp_inj) m

/-- Total dual weight `∑ m, W̄(m, N, p̄) = (1 + ∑ j, p̄ⱼ)^N`. -/
theorem sum_krawtchoukDualWeight_eq {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) :
    ∑ m : Site n N, krawtchoukDualWeight N p hp hp_inj m =
      (1 + ∑ j, krawtchoukPBar p hp hp_inj j) ^ N :=
  sum_multiChooseWeight_eq (krawtchoukPBar p hp hp_inj)

/-- Total dual weight expressed directly in `p`: `∑ m, W̄(m, N, p̄) = (1 + ∑ i, pᵢ)^N`. -/
theorem sum_krawtchoukDualWeight_eq_p {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) :
    ∑ m : Site n N, krawtchoukDualWeight N p hp hp_inj m = (1 + ∑ i, p i) ^ N := by
  rw [sum_krawtchoukDualWeight_eq, sum_krawtchoukPBar_eq]

/-- Orthogonality relation for multivariate Krawtchouk polynomials `P_m(x)`. -/
theorem krawtchoukPoly_orthogonality {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (m m' : Site n N) :
    ∑ x : Site n N,
        krawtchoukWeight N p x * krawtchoukPoly N p hp hp_inj x.val m.val *
          krawtchoukPoly N p hp hp_inj x.val m'.val =
      if m = m' then (krawtchoukDualWeight N p hp hp_inj m)⁻¹ else 0 :=
  finiteGenPoly_orthogonality (krawtchoukEta p) (krawtchoukU p hp hp_inj)
    (krawtchoukPBar p hp hp_inj) (sum_krawtchoukEta_mul_krawtchoukU hp hp_inj)
    (sum_krawtchoukEta_mul_krawtchoukU_mul hp hp_inj)
    (fun j ↦ (krawtchoukPBar_pos hp hp_inj j).ne') m m'

/-- Off-diagonal orthogonality `∑ x, W(x) P_m(x) P_{m'}(x) = 0` for `m ≠ m'`. -/
theorem krawtchoukPoly_orthogonality_of_ne {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) {m m' : Site n N} (hmm' : m ≠ m') :
    ∑ x : Site n N,
        krawtchoukWeight N p x * krawtchoukPoly N p hp hp_inj x.val m.val *
          krawtchoukPoly N p hp hp_inj x.val m'.val = 0 := by
  rw [krawtchoukPoly_orthogonality hp hp_inj m m', ite_eq_right_iff.2 fun h ↦ absurd h hmm']

/-- Normalized orthonormal eigenfunction `Φ_m(x) = √W(x) P_m(x) √W̄(m)`. -/
def krawtchoukPhi {n : ℕ} (N : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (x m : Site n N) : ℝ :=
  finiteOrthonormalPhi (krawtchoukEta p) (krawtchoukPBar p hp hp_inj)
    (krawtchoukU p hp hp_inj) x m

/-- Unfolding lemma for `krawtchoukPhi`. -/
theorem krawtchoukPhi_def {n : ℕ} (N : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (x m : Site n N) :
    krawtchoukPhi N p hp hp_inj x m =
      finiteOrthonormalPhi (krawtchoukEta p) (krawtchoukPBar p hp hp_inj)
        (krawtchoukU p hp hp_inj) x m := (rfl)

/-- Product expansion of `krawtchoukPhi` in terms of `krawtchoukWeight` and
`krawtchoukDualWeight`. -/
theorem krawtchoukPhi_eq {n : ℕ} (N : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (x m : Site n N) :
    krawtchoukPhi N p hp hp_inj x m =
      Real.sqrt (krawtchoukWeight N p x) * krawtchoukPoly N p hp hp_inj x.val m.val *
        Real.sqrt (krawtchoukDualWeight N p hp hp_inj m) := by
  rw [krawtchoukPhi_def]
  change finiteOrthonormalPhi (krawtchoukEta p) (krawtchoukPBar p hp hp_inj)
    (Matrix.of (krawtchoukU p hp hp_inj)) x m = _
  rw [finiteOrthonormalPhi_def, krawtchoukWeight_def, krawtchoukDualWeight_def]
  congr 2

/-- Eigenvalue equation `∑ y, H(x, y) Φ_m(y) = E(m) Φ_m(x)`. -/
theorem krawtchoukHam_phi_eig {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (x m : Site n N) :
    ∑ y : Site n N, krawtchoukHam p x y * krawtchoukPhi N p hp hp_inj y m =
      krawtchoukEnergy hp hp_inj m * krawtchoukPhi N p hp hp_inj x m := by
  have heig := krawtchoukHam_mul_sqrt_poly hp hp_inj x m
  have hmul := congrArg (· * Real.sqrt (krawtchoukDualWeight N p hp hp_inj m)) heig
  simpa only [krawtchoukPhi_eq, Finset.sum_mul, mul_assoc] using hmul

/-- Orthonormality `∑ x, Φ_m(x) Φ_{m'}(x) = δ_{m, m'}`. -/
theorem krawtchoukPhi_orthonormal {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (m m' : Site n N) :
    ∑ x : Site n N, krawtchoukPhi N p hp hp_inj x m * krawtchoukPhi N p hp hp_inj x m' =
      if m = m' then 1 else 0 :=
  finiteOrthonormalPhi_orthonormal (krawtchoukEta_pos hp) (sum_krawtchoukEta_lt_one hp)
    (krawtchoukPBar_pos hp hp_inj) (sum_krawtchoukEta_mul_krawtchoukU hp hp_inj)
    (sum_krawtchoukEta_mul_krawtchoukU_mul hp hp_inj) m m'

/-- Completeness `∑ m, Φ_m(x) Φ_m(y) = δ_{x, y}`. -/
theorem krawtchoukPhi_complete {n N : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_inj : Function.Injective p) (x y : Site n N) :
    ∑ m : Site n N, krawtchoukPhi N p hp hp_inj x m * krawtchoukPhi N p hp hp_inj y m =
      if x = y then 1 else 0 :=
  finiteOrthonormalPhi_complete (krawtchoukEta_pos hp) (sum_krawtchoukEta_lt_one hp)
    (krawtchoukPBar_pos hp hp_inj) (sum_krawtchoukEta_mul_krawtchoukU hp hp_inj)
    (sum_krawtchoukEta_mul_krawtchoukU_mul hp hp_inj) x y

/-! ### 5. Multi-Krawtchouk Fermion Systems (Abstract CAR & `FiniteFockSpace`) -/

/-- Bilinear multi-Krawtchouk fermion Hamiltonian `H_f = ∑ x y, c_x† H(x, y) c_y`. -/
def krawtchoukFermionHam {n N : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    (p : Fin n → ℝ) (c cDag : Site n N → A) : A :=
  fermionHamiltonian (krawtchoukHam p) c cDag

/-- Unfolding lemma for `krawtchoukFermionHam`. -/
theorem krawtchoukFermionHam_def {n N : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    (p : Fin n → ℝ) (c cDag : Site n N → A) :
    krawtchoukFermionHam p c cDag = fermionHamiltonian (krawtchoukHam p) c cDag := (rfl)

/-- Momentum-space annihilator `ĉ_m = ∑ x, Φ_m(x) c_x`. -/
def krawtchoukModeAnnihilate {n N : ℕ} {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hp_inj : Function.Injective p)
    (c : Site n N → A) (m : Site n N) : A :=
  modeAnnihilate (fun m x ↦ krawtchoukPhi N p hp hp_inj x m) c m

/-- Unfolding lemma for `krawtchoukModeAnnihilate`. -/
theorem krawtchoukModeAnnihilate_def {n N : ℕ} {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hp_inj : Function.Injective p)
    (c : Site n N → A) (m : Site n N) :
    krawtchoukModeAnnihilate p hp hp_inj c m =
      modeAnnihilate (fun m x ↦ krawtchoukPhi N p hp hp_inj x m) c m := by rfl

/-- Momentum-space creator `ĉ_m† = ∑ x, Φ_m(x) c_x†`. -/
def krawtchoukModeCreate {n N : ℕ} {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hp_inj : Function.Injective p)
    (cDag : Site n N → A) (m : Site n N) : A :=
  modeCreate (fun m x ↦ krawtchoukPhi N p hp hp_inj x m) cDag m

/-- Unfolding lemma for `krawtchoukModeCreate`. -/
theorem krawtchoukModeCreate_def {n N : ℕ} {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hp_inj : Function.Injective p)
    (cDag : Site n N → A) (m : Site n N) :
    krawtchoukModeCreate p hp hp_inj cDag m =
      modeCreate (fun m x ↦ krawtchoukPhi N p hp hp_inj x m) cDag m := by rfl

/-- Inverse mode expansion `∑ m, Φ_m(x) ĉ_m = c_x`. -/
theorem krawtchoukModeAnnihilate_inversion {n N : ℕ} {A : Type*} [AddCommGroup A] [Module ℝ A]
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hp_inj : Function.Injective p)
    (c : Site n N → A) (x : Site n N) :
    ∑ m : Site n N, krawtchoukPhi N p hp hp_inj x m • krawtchoukModeAnnihilate p hp hp_inj c m =
      c x :=
  modeAnnihilate_inversion (krawtchoukPhi_complete hp hp_inj) c x

/-- Equivalence between position and momentum annihilator expansions. -/
theorem krawtchoukModeAnnihilate_iff_inversion {n N : ℕ} {A : Type*} [AddCommGroup A] [Module ℝ A]
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hp_inj : Function.Injective p)
    (c cHat : Site n N → A) :
    (∀ m, cHat m = krawtchoukModeAnnihilate p hp hp_inj c m) ↔
      (∀ x, c x = ∑ m, krawtchoukPhi N p hp hp_inj x m • cHat m) := by
  constructor
  · intro h x
    simp_rw [h, krawtchoukModeAnnihilate_inversion]
  · intro h m
    rw [krawtchoukModeAnnihilate_def, modeAnnihilate_def]
    simp_rw [h, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, krawtchoukPhi_orthonormal hp hp_inj m, ite_smul, one_smul,
      zero_smul]
    simp

/-- Inverse mode expansion `∑ m, Φ_m(x) ĉ_m† = c_x†`. -/
theorem krawtchoukModeCreate_inversion {n N : ℕ} {A : Type*} [AddCommGroup A] [Module ℝ A]
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hp_inj : Function.Injective p)
    (cDag : Site n N → A) (x : Site n N) :
    ∑ m : Site n N, krawtchoukPhi N p hp hp_inj x m • krawtchoukModeCreate p hp hp_inj cDag m =
      cDag x :=
  modeCreate_inversion (krawtchoukPhi_complete hp hp_inj) cDag x

/-- Equivalence between position and momentum creator expansions. -/
theorem krawtchoukModeCreate_iff_inversion {n N : ℕ} {A : Type*} [AddCommGroup A] [Module ℝ A]
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hp_inj : Function.Injective p)
    (cDag cDagHat : Site n N → A) :
    (∀ m, cDagHat m = krawtchoukModeCreate p hp hp_inj cDag m) ↔
      (∀ x, cDag x = ∑ m, krawtchoukPhi N p hp hp_inj x m • cDagHat m) := by
  constructor
  · intro h x
    simp_rw [h, krawtchoukModeCreate_inversion]
  · intro h m
    rw [krawtchoukModeCreate_def, modeCreate_def]
    simp_rw [h, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, krawtchoukPhi_orthonormal hp hp_inj m, ite_smul, one_smul,
      zero_smul]
    simp

/-- Canonical anticommutation relations for the momentum-space Krawtchouk modes. -/
theorem isCarFamily_krawtchoukMode {n N : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hp_inj : Function.Injective p)
    {c cDag : Site n N → A} (hcar : IsCarFamily c cDag) :
    IsCarFamily (krawtchoukModeAnnihilate p hp hp_inj c)
      (krawtchoukModeCreate p hp hp_inj cDag) :=
  isCarFamily_mode hcar (krawtchoukPhi_orthonormal hp hp_inj)

/-- Diagonalization `H_f = ∑ m, E(m) ĉ_m† ĉ_m` in momentum-space modes. -/
theorem krawtchoukFermionHam_diag {n N : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hp_inj : Function.Injective p)
    (c cDag : Site n N → A) :
    krawtchoukFermionHam p c cDag =
      ∑ m : Site n N, krawtchoukEnergy hp hp_inj m •
        (krawtchoukModeCreate p hp hp_inj cDag m * krawtchoukModeAnnihilate p hp hp_inj c m) :=
  fermionHamiltonian_diag (krawtchoukPhi_complete hp hp_inj)
    (krawtchoukHam_phi_eig hp hp_inj) c cDag

/-- Commutator `[H_f, ĉ_m†] = E(m) ĉ_m†`. -/
theorem krawtchoukFermionHam_comm_create {n N : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hp_inj : Function.Injective p)
    {c cDag : Site n N → A} (hcar : IsCarFamily c cDag) (m : Site n N) :
    krawtchoukFermionHam p c cDag * krawtchoukModeCreate p hp hp_inj cDag m -
        krawtchoukModeCreate p hp hp_inj cDag m * krawtchoukFermionHam p c cDag =
      krawtchoukEnergy hp hp_inj m • krawtchoukModeCreate p hp hp_inj cDag m :=
  fermionHamiltonian_comm_create hcar (krawtchoukPhi_complete hp hp_inj)
    (krawtchoukHam_phi_eig hp hp_inj) m

/-- Commutator `[H_f, ĉ_m] = -E(m) ĉ_m`. -/
theorem krawtchoukFermionHam_comm_annihilate {n N : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hp_inj : Function.Injective p)
    {c cDag : Site n N → A} (hcar : IsCarFamily c cDag) (m : Site n N) :
    krawtchoukFermionHam p c cDag * krawtchoukModeAnnihilate p hp hp_inj c m -
        krawtchoukModeAnnihilate p hp hp_inj c m * krawtchoukFermionHam p c cDag =
      -(krawtchoukEnergy hp hp_inj m) • krawtchoukModeAnnihilate p hp hp_inj c m :=
  fermionHamiltonian_comm_annihilate hcar (krawtchoukPhi_complete hp hp_inj)
    (krawtchoukHam_phi_eig hp hp_inj) m

private lemma isCarFamily_finiteFock_site {n N : ℕ} [LinearOrder (Site n N)] :
    IsCarFamily (finiteFockAnnihilate (I := Site n N)) (finiteFockCreate (I := Site n N)) := by
  have h := @isCarFamily_finiteFock (Site n N) (instFintypeSite n N) ‹_›
  convert h

/-- Concrete `FiniteFockSpace` multi-Krawtchouk fermion Hamiltonian parameterized by an order on
`Site n N`. -/
def krawtchoukFiniteFockHam {n N : ℕ} [LinearOrder (Site n N)] (p : Fin n → ℝ) :
    FiniteFockSpace (Site n N) →L[ℝ] FiniteFockSpace (Site n N) :=
  krawtchoukFermionHam p (finiteFockAnnihilate (I := Site n N)) (finiteFockCreate (I := Site n N))

/-- Unfolding lemma for `krawtchoukFiniteFockHam`. -/
theorem krawtchoukFiniteFockHam_def {n N : ℕ} [LinearOrder (Site n N)] (p : Fin n → ℝ) :
    krawtchoukFiniteFockHam p =
      krawtchoukFermionHam p (finiteFockAnnihilate (I := Site n N))
        (finiteFockCreate (I := Site n N)) := (rfl)

/-- Self-adjointness of `krawtchoukFiniteFockHam p` on `FiniteFockSpace (Site n N)`. -/
theorem isSelfAdjoint_krawtchoukFiniteFockHam {n N : ℕ} [LinearOrder (Site n N)]
    (p : Fin n → ℝ) : IsSelfAdjoint (krawtchoukFiniteFockHam (N := N) p) := by
  rw [krawtchoukFiniteFockHam_def, krawtchoukFermionHam_def]
  exact isSelfAdjoint_finiteFockHamiltonian (I := Site n N) (krawtchoukHam_symm p)

/-- CAR for the concrete `FiniteFockSpace` momentum-space Krawtchouk modes. -/
theorem isCarFamily_krawtchoukFiniteFockMode {n N : ℕ} [LinearOrder (Site n N)]
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hp_inj : Function.Injective p) :
    IsCarFamily
      (krawtchoukModeAnnihilate p hp hp_inj (finiteFockAnnihilate (I := Site n N)))
      (krawtchoukModeCreate p hp hp_inj (finiteFockCreate (I := Site n N))) :=
  isCarFamily_krawtchoukMode hp hp_inj isCarFamily_finiteFock_site

/-- Adjoint relation between concrete `FiniteFockSpace` Krawtchouk mode creators and
annihilators. -/
theorem krawtchoukFiniteFockModeCreate_adjoint {n N : ℕ} [LinearOrder (Site n N)]
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hp_inj : Function.Injective p) (m : Site n N) :
    ContinuousLinearMap.adjoint
        (krawtchoukModeCreate p hp hp_inj (finiteFockCreate (I := Site n N)) m) =
      krawtchoukModeAnnihilate p hp hp_inj (finiteFockAnnihilate (I := Site n N)) m := by
  simp only [krawtchoukModeCreate_def, krawtchoukModeAnnihilate_def, modeCreate_def,
    modeAnnihilate_def, map_sum, map_smul, finiteFockCreate_adjoint]

/-- Adjoint relation from concrete `FiniteFockSpace` Krawtchouk mode annihilators to creators. -/
theorem krawtchoukFiniteFockModeAnnihilate_adjoint {n N : ℕ} [LinearOrder (Site n N)]
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hp_inj : Function.Injective p) (m : Site n N) :
    ContinuousLinearMap.adjoint
        (krawtchoukModeAnnihilate p hp hp_inj (finiteFockAnnihilate (I := Site n N)) m) =
      krawtchoukModeCreate p hp hp_inj (finiteFockCreate (I := Site n N)) m := by
  rw [← krawtchoukFiniteFockModeCreate_adjoint hp hp_inj m, ContinuousLinearMap.adjoint_adjoint]

/-- Diagonalization of `krawtchoukFiniteFockHam p` on `FiniteFockSpace (Site n N)`. -/
theorem krawtchoukFiniteFockHam_diag {n N : ℕ} [LinearOrder (Site n N)]
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hp_inj : Function.Injective p) :
    krawtchoukFiniteFockHam p =
      ∑ m : Site n N, krawtchoukEnergy hp hp_inj m •
        (krawtchoukModeCreate p hp hp_inj (finiteFockCreate (I := Site n N)) m *
          krawtchoukModeAnnihilate p hp hp_inj (finiteFockAnnihilate (I := Site n N)) m) :=
  krawtchoukFermionHam_diag hp hp_inj (finiteFockAnnihilate (I := Site n N))
    (finiteFockCreate (I := Site n N))

/-- Concrete `FiniteFockSpace` creation commutator `[H_f, ĉ_m†] = E(m) ĉ_m†`. -/
theorem krawtchoukFiniteFockHam_comm_create {n N : ℕ} [LinearOrder (Site n N)]
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hp_inj : Function.Injective p) (m : Site n N) :
    krawtchoukFiniteFockHam p *
          krawtchoukModeCreate p hp hp_inj (finiteFockCreate (I := Site n N)) m -
        krawtchoukModeCreate p hp hp_inj (finiteFockCreate (I := Site n N)) m *
          krawtchoukFiniteFockHam p =
      krawtchoukEnergy hp hp_inj m •
        krawtchoukModeCreate p hp hp_inj (finiteFockCreate (I := Site n N)) m :=
  krawtchoukFermionHam_comm_create hp hp_inj isCarFamily_finiteFock_site m

/-- Concrete `FiniteFockSpace` annihilation commutator `[H_f, ĉ_m] = -E(m) ĉ_m`. -/
theorem krawtchoukFiniteFockHam_comm_annihilate {n N : ℕ} [LinearOrder (Site n N)]
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hp_inj : Function.Injective p) (m : Site n N) :
    krawtchoukFiniteFockHam p *
          krawtchoukModeAnnihilate p hp hp_inj (finiteFockAnnihilate (I := Site n N)) m -
        krawtchoukModeAnnihilate p hp hp_inj (finiteFockAnnihilate (I := Site n N)) m *
          krawtchoukFiniteFockHam p =
      -(krawtchoukEnergy hp hp_inj m) •
        krawtchoukModeAnnihilate p hp hp_inj (finiteFockAnnihilate (I := Site n N)) m :=
  krawtchoukFermionHam_comm_annihilate hp hp_inj isCarFamily_finiteFock_site m

/-- Standing-hypothesis excitation existence (`2 ≤ n`, `n < N`): `Site n N` contains a strictly
positive-energy mode. -/
theorem krawtchouk_exists_pos_energy_of_standing {n N : ℕ} (hn : 2 ≤ n) (hN : n < N)
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hp_inj : Function.Injective p) :
    ∃ m : Site n N, m ≠ 0 ∧ 0 < krawtchoukEnergy hp hp_inj m := by
  have hn_pos : 0 < n := by omega
  have hN_pos : 0 < N := by omega
  let m : Site n N := siteStepUp (0 : Site n N) ⟨0, hn_pos⟩ (by simp [hN_pos])
  have hm_ne : m ≠ 0 := by
    intro h0
    have hval := congrArg (fun x : Site n N ↦ x.val ⟨0, hn_pos⟩) h0
    simp [m] at hval
  exact ⟨m, hm_ne, krawtchoukEnergy_pos_of_ne_zero hp hp_inj hm_ne⟩

/-- Non-vacuity witness instantiating `2 ≤ n`, `n < N`, strictly increasing positive `p`, a local
`LinearOrder (Site n N)` instance, and all concrete `FiniteFockSpace` spectral & CAR
properties. -/
theorem krawtchouk_standing_witness :
    ∃ (n N : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hp_inj : Function.Injective p),
      2 ≤ n ∧ n < N ∧ StrictMono p ∧
      ∃ (inst : LinearOrder (Site n N)),
        Nonempty (FiniteFockSpace (Site n N)) ∧
        IsSelfAdjoint (@krawtchoukFiniteFockHam n N inst p) ∧
        IsCarFamily
          (krawtchoukModeAnnihilate p hp hp_inj
            (@finiteFockAnnihilate (Site n N) (instFintypeSite n N) inst))
          (krawtchoukModeCreate p hp hp_inj
            (@finiteFockCreate (Site n N) (instFintypeSite n N) inst)) ∧
        (∀ m : Site n N,
          @krawtchoukFiniteFockHam n N inst p *
              krawtchoukModeCreate p hp hp_inj
                (@finiteFockCreate (Site n N) (instFintypeSite n N) inst) m -
            krawtchoukModeCreate p hp hp_inj
                (@finiteFockCreate (Site n N) (instFintypeSite n N) inst) m *
              @krawtchoukFiniteFockHam n N inst p =
            krawtchoukEnergy hp hp_inj m •
              krawtchoukModeCreate p hp hp_inj
                (@finiteFockCreate (Site n N) (instFintypeSite n N) inst) m) := by
  let p : Fin 2 → ℝ := fun i ↦ (i.1 : ℝ) + 1
  have hp_pos : ∀ i, 0 < p i := fun i ↦ by positivity
  have hp_mono : StrictMono p := fun i j hij ↦ by
    dsimp only [p]
    have hij' : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.2 hij
    linarith
  let instOrd : LinearOrder (Site 2 3) :=
    LinearOrder.lift' (Fintype.equivFin (Site 2 3)) (Fintype.equivFin (Site 2 3)).injective
  refine ⟨2, 3, p, hp_pos, hp_mono.injective, by decide, by decide, hp_mono,
    instOrd, ⟨0⟩, @isSelfAdjoint_krawtchoukFiniteFockHam 2 3 instOrd p,
    @isCarFamily_krawtchoukFiniteFockMode 2 3 instOrd p hp_pos hp_mono.injective,
    @krawtchoukFiniteFockHam_comm_create 2 3 instOrd p hp_pos hp_mono.injective⟩

end

end

end Papers.arxiv_2502_05455

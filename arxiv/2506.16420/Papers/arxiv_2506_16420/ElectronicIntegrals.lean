module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Electron Integrals, Coulomb/Exchange Operators, and Nondegeneracy Assumption `(H)`

Shared electronic-structure carriers and algebraic identities used across Section 3.4, Section 4,
and Appendix A of Laura Grazioli, Yukuan Hu, and Eric Cancès (`arXiv:2506.16420v2`) under standard
Lean axioms.

## Main declarations

* `TwoElectronIntegrals`, `TwoElectronIntegrals.antisym`, `TwoElectronIntegrals.transform`: real
  Mulliken (chemist's) two-electron integral tensor `(pq|rs)` with 8-fold real symmetry,
  antisymmetrized integrals `(pq||rs) := (pq|rs) - (ps|rq)`, and orthogonal basis change.
* `coulombMatrix`, `exchangeMatrix`, `ghfTwoBodyMatrix`: Coulomb `J(γ)`, exchange `K(γ)`, and
  two-body `G(γ) = J(γ) - K(γ)` matrix operators (Eq. `eqn:HF Coulomb exchange term`), together
  with ℝ/ℂ-linearity, Hermiticity, trace symmetry, and continuous ℝ-linear map bundles.
* `ghfEnergy`, `ghfFockMatrix`, `uhfEnergy`, `rhfFockMatrix`: general Hartree–Fock and
  `\eta`-scaled unrestricted Hartree–Fock energy functionals and Fock matrices.
* `HasNonDegenerateOrbitalSums`, `HasNonDegenerateOrbitalSums.single_gap_pos`,
  `HasNonDegenerateOrbitalSums.single_gap_injective`: Assumption `(H)` (`LR_Kahler_v2.tex`
  lines 693–695) and injectivity/positivity of single-excitation orbital energy gaps.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 3.4
  (lines 610–629), Section 4 (lines 684–695, 740–745), and Appendix A.3 (lines 1084, 1146).

## Formalization Notes

* On line 686, the cross-spin shorthand `(\kappa\mu|\lambda\nu)_{\sigma\sigma'} :=
  (\kappa_\sigma\lambda_\sigma|\mu_{\sigma'}\nu_{\sigma'})` (`\sigma \neq \sigma'`) transposes the
  middle indices `\mu, \lambda` relative to the Mulliken convention `(pq|rs)` of line 614; see
  `FockSlaterCondon` for the concrete counterexample (and `FockPerturbation` for the
  consistent Mulliken specialization).
-/
public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex Matrix

/-! ### 1. Real Mulliken Two-Electron Integrals and Antisymmetrization -/

/-- Real Mulliken (chemist's) two-electron integral tensor `(pq|rs)` on `Nb` real orbitals,
satisfying the 8-fold real symmetry `(pq|rs) = (qp|rs) = (pq|sr) = (rs|pq)`. -/
@[ext]
structure TwoElectronIntegrals (Nb : ℕ) where
  /-- Raw four-index real integral `(pq|rs)`. -/
  val : Fin Nb → Fin Nb → Fin Nb → Fin Nb → ℝ
  /-- Symmetry `(pq|rs) = (qp|rs)` in the first electron's orbitals. -/
  symm_left : ∀ p q r s, val p q r s = val q p r s
  /-- Symmetry `(pq|rs) = (pq|sr)` in the second electron's orbitals. -/
  symm_right : ∀ p q r s, val p q r s = val p q s r
  /-- Particle-exchange symmetry `(pq|rs) = (rs|pq)`. -/
  symm_pair : ∀ p q r s, val p q r s = val r s p q

private theorem sum4_swap_pairs {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    (f : ι → ι → ι → ι → α) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  have h2 : (∑ a, ∑ c, ∑ b, ∑ d, f a b c d) = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d :=
    Finset.sum_comm
  have h3 : (∑ c, ∑ a, ∑ b, ∑ d, f a b c d) = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  have h4 : (∑ c, ∑ a, ∑ d, ∑ b, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
  exact ((h1.trans h2).trans h3).trans h4

namespace TwoElectronIntegrals

variable {Nb : ℕ}

instance instCoeFun : CoeFun (TwoElectronIntegrals Nb)
    (fun _ ↦ Fin Nb → Fin Nb → Fin Nb → Fin Nb → ℝ) :=
  ⟨TwoElectronIntegrals.val⟩

@[simp]
theorem coe_mk (f : Fin Nb → Fin Nb → Fin Nb → Fin Nb → ℝ) (h₁ h₂ h₃) :
    ((⟨f, h₁, h₂, h₃⟩ : TwoElectronIntegrals Nb) : Fin Nb → Fin Nb → Fin Nb → Fin Nb → ℝ) = f :=
  by rfl

/-- Antisymmetrized two-electron integral `(pq||rs) := (pq|rs) - (ps|rq)`. -/
def antisym (V : TwoElectronIntegrals Nb) (p q r s : Fin Nb) : ℝ :=
  V p q r s - V p s r q

theorem antisym_def (V : TwoElectronIntegrals Nb) (p q r s : Fin Nb) :
    V.antisym p q r s = V p q r s - V p s r q := by rfl

@[simp, grind =]
theorem antisym_apply (V : TwoElectronIntegrals Nb) (p q r s : Fin Nb) :
    V.antisym p q r s = V p q r s - V p s r q := by rfl

/-- Particle-pair symmetry `(rs||pq) = (pq||rs)`. -/
theorem antisym_swap_pair (V : TwoElectronIntegrals Nb) (p q r s : Fin Nb) :
    V.antisym r s p q = V.antisym p q r s := by
  simp only [antisym_apply]
  rw [V.symm_pair r s p q, V.symm_pair r q p s, V.symm_left p s r q, V.symm_right s p r q]

/-- Ket-orbital antisymmetry `(ps||rq) = -(pq||rs)`. -/
theorem antisym_swap_ket (V : TwoElectronIntegrals Nb) (p q r s : Fin Nb) :
    V.antisym p s r q = -V.antisym p q r s := by
  simp only [antisym_apply]; ring

/-- Simultaneous bra/ket swap `(qp||sr) = (pq||rs)` (in particular `(ia||jb) = (ai||bj)`). -/
theorem antisym_swap_both (V : TwoElectronIntegrals Nb) (p q r s : Fin Nb) :
    V.antisym q p s r = V.antisym p q r s := by
  simp only [antisym_apply]
  rw [V.symm_left q p s r, V.symm_right p q s r, V.symm_pair q r s p, V.symm_left s p q r,
    V.symm_right p s q r]

theorem antisym_self_same (V : TwoElectronIntegrals Nb) (p : Fin Nb) :
    V.antisym p p p p = 0 := by
  simp [antisym_apply]

/-- Diagonal-exchange identity `(aa||ii) = -(ai||ia)`. -/
theorem antisym_diag_eq_neg_exchange (V : TwoElectronIntegrals Nb) (a i : Fin Nb) :
    V.antisym a a i i = -V.antisym a i i a := by
  simp only [antisym_apply]; ring

/-- Transformation of two-electron integrals under a real matrix `Φ` of orbital coefficients:
`(pq|rs)_Φ = ∑_{κ,λ,μ,ν} Φ_{κp} Φ_{λq} Φ_{μr} Φ_{νs} (κλ|μν)`. -/
def transform (V : TwoElectronIntegrals Nb) (Φ : Matrix (Fin Nb) (Fin Nb) ℝ) :
    TwoElectronIntegrals Nb where
  val p q r s :=
    ∑ κ, ∑ l, ∑ μ, ∑ ν, Φ κ p * Φ l q * Φ μ r * Φ ν s * V κ l μ ν
  symm_left p q r s := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun κ _ ↦
      Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [V.symm_left κ l μ ν]; ring
  symm_right p q r s := by
    refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [V.symm_right κ l μ ν]; ring
  symm_pair p q r s := by
    rw [sum4_swap_pairs]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
      Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [V.symm_pair κ l μ ν]; ring

@[simp]
theorem transform_apply (V : TwoElectronIntegrals Nb) (Φ : Matrix (Fin Nb) (Fin Nb) ℝ)
    (p q r s : Fin Nb) :
    V.transform Φ p q r s =
      ∑ κ, ∑ l, ∑ μ, ∑ ν, Φ κ p * Φ l q * Φ μ r * Φ ν s * V κ l μ ν := by rfl

@[simp]
theorem transform_one (V : TwoElectronIntegrals Nb) : V.transform 1 = V := by
  ext p q r s
  simp only [transform_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single p, Finset.sum_eq_single q, Finset.sum_eq_single r,
    Finset.sum_eq_single s]
  · simp
  · intro ν _ hν; simp [hν]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · intro μ _ hμ; simp [hμ]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · intro l _ hl; simp [hl]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · intro κ _ hκ; simp [hκ]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

end TwoElectronIntegrals

/-! ### 2. Coulomb `J`, Exchange `K`, and GHF Two-Body `G = J - K` Operators -/

/-- Coulomb matrix `[J(γ)]_{pq} := ∑_{r,s} (pq|rs) γ_{sr}` (Eq. `eqn:HF Coulomb exchange term`). -/
def coulombMatrix {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) : Matrix (Fin Nb) (Fin Nb) ℂ :=
  Matrix.of fun p q ↦ ∑ r, ∑ s, (V p q r s : ℂ) * γ s r

theorem coulombMatrix_def {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    coulombMatrix V γ = Matrix.of fun p q ↦ ∑ r, ∑ s, (V p q r s : ℂ) * γ s r := by rfl

@[simp, grind =]
theorem coulombMatrix_apply {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) (p q : Fin Nb) :
    coulombMatrix V γ p q = ∑ r, ∑ s, (V p q r s : ℂ) * γ s r := by rfl

/-- Exchange matrix `[K(γ)]_{pq} := ∑_{r,s} (ps|rq) γ_{sr}` (Eq. `eqn:HF Coulomb exchange term`). -/
def exchangeMatrix {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) : Matrix (Fin Nb) (Fin Nb) ℂ :=
  Matrix.of fun p q ↦ ∑ r, ∑ s, (V p s r q : ℂ) * γ s r

theorem exchangeMatrix_def {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    exchangeMatrix V γ = Matrix.of fun p q ↦ ∑ r, ∑ s, (V p s r q : ℂ) * γ s r := by rfl

@[simp, grind =]
theorem exchangeMatrix_apply {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) (p q : Fin Nb) :
    exchangeMatrix V γ p q = ∑ r, ∑ s, (V p s r q : ℂ) * γ s r := by rfl

/-- Mean-field two-body operator `G(γ) := J(γ) - K(γ)` (`LR_Kahler_v2.tex` line 624). -/
def ghfTwoBodyMatrix {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) : Matrix (Fin Nb) (Fin Nb) ℂ :=
  coulombMatrix V γ - exchangeMatrix V γ

theorem ghfTwoBodyMatrix_def {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    ghfTwoBodyMatrix V γ = coulombMatrix V γ - exchangeMatrix V γ := by rfl

@[simp, grind =]
theorem ghfTwoBodyMatrix_apply {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) (p q : Fin Nb) :
    ghfTwoBodyMatrix V γ p q = ∑ r, ∑ s, (V.antisym p q r s : ℂ) * γ s r := by
  simp only [ghfTwoBodyMatrix, Matrix.sub_apply, coulombMatrix_apply, exchangeMatrix_apply,
    ← Finset.sum_sub_distrib, TwoElectronIntegrals.antisym_apply, Complex.ofReal_sub, sub_mul]

@[simp]
theorem coulombMatrix_zero {Nb : ℕ} (V : TwoElectronIntegrals Nb) :
    coulombMatrix V 0 = 0 := by ext p q; simp

@[simp]
theorem exchangeMatrix_zero {Nb : ℕ} (V : TwoElectronIntegrals Nb) :
    exchangeMatrix V 0 = 0 := by ext p q; simp

@[simp]
theorem ghfTwoBodyMatrix_zero {Nb : ℕ} (V : TwoElectronIntegrals Nb) :
    ghfTwoBodyMatrix V 0 = 0 := by simp [ghfTwoBodyMatrix]

theorem coulombMatrix_add {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (M N : Matrix (Fin Nb) (Fin Nb) ℂ) :
    coulombMatrix V (M + N) = coulombMatrix V M + coulombMatrix V N := by
  ext p q; simp [mul_add, Finset.sum_add_distrib]

theorem exchangeMatrix_add {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (M N : Matrix (Fin Nb) (Fin Nb) ℂ) :
    exchangeMatrix V (M + N) = exchangeMatrix V M + exchangeMatrix V N := by
  ext p q; simp [mul_add, Finset.sum_add_distrib]

theorem ghfTwoBodyMatrix_add {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (M N : Matrix (Fin Nb) (Fin Nb) ℂ) :
    ghfTwoBodyMatrix V (M + N) = ghfTwoBodyMatrix V M + ghfTwoBodyMatrix V N := by
  simp only [ghfTwoBodyMatrix, coulombMatrix_add, exchangeMatrix_add]; abel

theorem coulombMatrix_sub {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (M N : Matrix (Fin Nb) (Fin Nb) ℂ) :
    coulombMatrix V (M - N) = coulombMatrix V M - coulombMatrix V N := by
  ext p q; simp [mul_sub, Finset.sum_sub_distrib]

theorem exchangeMatrix_sub {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (M N : Matrix (Fin Nb) (Fin Nb) ℂ) :
    exchangeMatrix V (M - N) = exchangeMatrix V M - exchangeMatrix V N := by
  ext p q; simp [mul_sub, Finset.sum_sub_distrib]

theorem ghfTwoBodyMatrix_sub {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (M N : Matrix (Fin Nb) (Fin Nb) ℂ) :
    ghfTwoBodyMatrix V (M - N) = ghfTwoBodyMatrix V M - ghfTwoBodyMatrix V N := by
  simp only [ghfTwoBodyMatrix, coulombMatrix_sub, exchangeMatrix_sub]; abel

theorem coulombMatrix_smul {Nb : ℕ} (V : TwoElectronIntegrals Nb) (c : ℂ)
    (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    coulombMatrix V (c • M) = c • coulombMatrix V M := by
  ext p q; simp only [coulombMatrix_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

theorem exchangeMatrix_smul {Nb : ℕ} (V : TwoElectronIntegrals Nb) (c : ℂ)
    (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    exchangeMatrix V (c • M) = c • exchangeMatrix V M := by
  ext p q; simp only [exchangeMatrix_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

theorem ghfTwoBodyMatrix_smul {Nb : ℕ} (V : TwoElectronIntegrals Nb) (c : ℂ)
    (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    ghfTwoBodyMatrix V (c • M) = c • ghfTwoBodyMatrix V M := by
  simp [ghfTwoBodyMatrix, coulombMatrix_smul, exchangeMatrix_smul, smul_sub]

theorem coulombMatrix_real_smul {Nb : ℕ} (V : TwoElectronIntegrals Nb) (c : ℝ)
    (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    coulombMatrix V (c • M) = c • coulombMatrix V M := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c M, coulombMatrix_smul,
    ← RCLike.real_smul_eq_coe_smul (K := ℂ)]

theorem exchangeMatrix_real_smul {Nb : ℕ} (V : TwoElectronIntegrals Nb) (c : ℝ)
    (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    exchangeMatrix V (c • M) = c • exchangeMatrix V M := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c M, exchangeMatrix_smul,
    ← RCLike.real_smul_eq_coe_smul (K := ℂ)]

theorem ghfTwoBodyMatrix_real_smul {Nb : ℕ} (V : TwoElectronIntegrals Nb) (c : ℝ)
    (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    ghfTwoBodyMatrix V (c • M) = c • ghfTwoBodyMatrix V M := by
  simp [ghfTwoBodyMatrix, coulombMatrix_real_smul, exchangeMatrix_real_smul, smul_sub]

/-- `coulombMatrix V` as a continuous `ℝ`-linear endomorphism of `Matrix (Fin Nb) (Fin Nb) ℂ`. -/
def coulombCLM {Nb : ℕ} (V : TwoElectronIntegrals Nb) :
    Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := coulombMatrix V
      map_add' := coulombMatrix_add V
      map_smul' := fun c M ↦ coulombMatrix_real_smul V c M }

/-- `exchangeMatrix V` as a continuous `ℝ`-linear endomorphism of `Matrix (Fin Nb) (Fin Nb) ℂ`. -/
def exchangeCLM {Nb : ℕ} (V : TwoElectronIntegrals Nb) :
    Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := exchangeMatrix V
      map_add' := exchangeMatrix_add V
      map_smul' := fun c M ↦ exchangeMatrix_real_smul V c M }

/-- `ghfTwoBodyMatrix V` as a continuous `ℝ`-linear endomorphism of `Matrix (Fin Nb) (Fin Nb) ℂ`. -/
def ghfTwoBodyCLM {Nb : ℕ} (V : TwoElectronIntegrals Nb) :
    Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ :=
  coulombCLM V - exchangeCLM V

@[simp]
theorem coulombCLM_apply {Nb : ℕ} (V : TwoElectronIntegrals Nb) (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    coulombCLM V M = coulombMatrix V M := by rfl

@[simp]
theorem exchangeCLM_apply {Nb : ℕ} (V : TwoElectronIntegrals Nb) (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    exchangeCLM V M = exchangeMatrix V M := by rfl

@[simp]
theorem ghfTwoBodyCLM_apply {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    ghfTwoBodyCLM V M = ghfTwoBodyMatrix V M := by rfl

theorem coulombMatrix_isHermitian {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    {γ : Matrix (Fin Nb) (Fin Nb) ℂ} (hγ : γ.IsHermitian) :
    (coulombMatrix V γ).IsHermitian := by
  ext p q
  simp only [conjTranspose_apply, coulombMatrix_apply, star_sum, star_mul', star_def, conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hsr : starRingEnd ℂ (γ r s) = γ s r := congrFun (congrFun hγ.eq s) r
  rw [hsr, V.symm_left q p s r, V.symm_right p q s r]

theorem exchangeMatrix_isHermitian {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    {γ : Matrix (Fin Nb) (Fin Nb) ℂ} (hγ : γ.IsHermitian) :
    (exchangeMatrix V γ).IsHermitian := by
  ext p q
  simp only [conjTranspose_apply, exchangeMatrix_apply, star_sum, star_mul', star_def, conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hsr : starRingEnd ℂ (γ r s) = γ s r := congrFun (congrFun hγ.eq s) r
  rw [hsr, V.symm_pair q r s p, V.symm_left s p q r, V.symm_right p s q r]

theorem ghfTwoBodyMatrix_isHermitian {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    {γ : Matrix (Fin Nb) (Fin Nb) ℂ} (hγ : γ.IsHermitian) :
    (ghfTwoBodyMatrix V γ).IsHermitian :=
  (coulombMatrix_isHermitian V hγ).sub (exchangeMatrix_isHermitian V hγ)

theorem trace_coulombMatrix_mul_comm {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (M N : Matrix (Fin Nb) (Fin Nb) ℂ) :
    (coulombMatrix V M * N).trace = (coulombMatrix V N * M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, coulombMatrix_apply, Finset.sum_mul]
  rw [sum4_swap_pairs]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [V.symm_pair p q r s]; ring

theorem trace_exchangeMatrix_mul_comm {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (M N : Matrix (Fin Nb) (Fin Nb) ℂ) :
    (exchangeMatrix V M * N).trace = (exchangeMatrix V N * M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, exchangeMatrix_apply, Finset.sum_mul]
  rw [sum4_swap_pairs]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [V.symm_pair p s r q, V.symm_left r q p s, V.symm_right q r p s]; ring

theorem trace_ghfTwoBodyMatrix_mul_comm {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (M N : Matrix (Fin Nb) (Fin Nb) ℂ) :
    (ghfTwoBodyMatrix V M * N).trace = (ghfTwoBodyMatrix V N * M).trace := by
  simp only [ghfTwoBodyMatrix, Matrix.sub_mul, Matrix.trace_sub,
    trace_coulombMatrix_mul_comm, trace_exchangeMatrix_mul_comm]

/-! ### 3. GHF and `\eta`-Scaled UHF Energy Functionals & Fock Matrices -/

/-- General Hartree–Fock energy functional
`E^{\mathrm{GHF}}(\gamma) = \mathrm{Re}\,\mathrm{Tr}(h\gamma) +
\frac{1}{2}\mathrm{Re}\,\mathrm{Tr}(G(\gamma)\gamma)` (`LR_Kahler_v2.tex` line 622). -/
def ghfEnergy {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) : ℝ :=
  (h * γ).trace.re + (1 / 2 : ℝ) * (ghfTwoBodyMatrix V γ * γ).trace.re

theorem ghfEnergy_def {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    ghfEnergy h V γ = (h * γ).trace.re + (1 / 2 : ℝ) * (ghfTwoBodyMatrix V γ * γ).trace.re := by rfl

/-- GHF Fock matrix `H_\gamma = h + G(\gamma)` (`LR_Kahler_v2.tex` line 629). -/
def ghfFockMatrix {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) : Matrix (Fin Nb) (Fin Nb) ℂ :=
  h + ghfTwoBodyMatrix V γ

theorem ghfFockMatrix_def {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    ghfFockMatrix h V γ = h + ghfTwoBodyMatrix V γ := by rfl

/-- `\eta`-scaled unrestricted Hartree–Fock energy functional `E^{\mathrm{UHF}}_\eta(\gamma_\alpha,
\gamma_\beta)` (Eq. `eqn:HF energy functional`, `LR_Kahler_v2.tex` lines 742–744). -/
def uhfEnergy {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb) (η : ℝ)
    (γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ) : ℝ :=
  (h * γα).trace.re + (h * γβ).trace.re +
    (η / 2) * (coulombMatrix V (γα + γβ) * (γα + γβ)).trace.re -
    (η / 2) * (exchangeMatrix V γα * γα).trace.re -
    (η / 2) * (exchangeMatrix V γβ * γβ).trace.re

theorem uhfEnergy_def {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    uhfEnergy h V η γα γβ =
      (h * γα).trace.re + (h * γβ).trace.re +
        (η / 2) * (coulombMatrix V (γα + γβ) * (γα + γβ)).trace.re -
        (η / 2) * (exchangeMatrix V γα * γα).trace.re -
        (η / 2) * (exchangeMatrix V γβ * γβ).trace.re := by rfl

/-- Restricted Hartree–Fock effective Fock matrix `H_{\eta,\gamma} = h + 2\eta J(\gamma) -
\eta K(\gamma)` (`LR_Kahler_v2.tex` line 1084). -/
def rhfFockMatrix {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (γ : Matrix (Fin Nb) (Fin Nb) ℂ) : Matrix (Fin Nb) (Fin Nb) ℂ :=
  h + (2 * η) • coulombMatrix V γ - η • exchangeMatrix V γ

theorem rhfFockMatrix_def {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    rhfFockMatrix h V η γ = h + (2 * η) • coulombMatrix V γ - η • exchangeMatrix V γ := by rfl

/-! ### 4. Assumption `(H)`: Nondegenerate Orbital Eigenvalues and Subset Sums -/

/-- Assumption `(H)` (`LR_Kahler_v2.tex` lines 693–695): the `Nb` one-electron eigenvalues
`\varepsilon_1^0 < \cdots < \varepsilon_{Nb}^0` are strictly increasing (nondegenerate) and the
`\binom{Nb}{Np}` sums of `Np` eigenvalues are all distinct. -/
def HasNonDegenerateOrbitalSums (Np Nb : ℕ) (ε : Fin Nb → ℝ) : Prop :=
  StrictMono ε ∧
    ∀ ⦃s₁ s₂ : Finset (Fin Nb)⦄, s₁.card = Np → s₂.card = Np →
      (∑ p ∈ s₁, ε p) = (∑ p ∈ s₂, ε p) → s₁ = s₂

theorem hasNonDegenerateOrbitalSums_def (Np Nb : ℕ) (ε : Fin Nb → ℝ) :
    HasNonDegenerateOrbitalSums Np Nb ε ↔
      StrictMono ε ∧
        ∀ ⦃s₁ s₂ : Finset (Fin Nb)⦄, s₁.card = Np → s₂.card = Np →
          (∑ p ∈ s₁, ε p) = (∑ p ∈ s₂, ε p) → s₁ = s₂ := Iff.rfl

@[simp, grind =]
theorem hasNonDegenerateOrbitalSums_iff (Np Nb : ℕ) (ε : Fin Nb → ℝ) :
    HasNonDegenerateOrbitalSums Np Nb ε ↔
      StrictMono ε ∧
        ∀ ⦃s₁ s₂ : Finset (Fin Nb)⦄, s₁.card = Np → s₂.card = Np →
          (∑ p ∈ s₁, ε p) = (∑ p ∈ s₂, ε p) → s₁ = s₂ := Iff.rfl

namespace HasNonDegenerateOrbitalSums

/-- Under Assumption `(H)`, every occupied–virtual orbital gap `\varepsilon_a - \varepsilon_i`
(`i < Np \le a`) is strictly positive. -/
theorem single_gap_pos {Np Nb : ℕ} {ε : Fin Nb → ℝ} (hH : HasNonDegenerateOrbitalSums Np Nb ε)
    {i a : Fin Nb} (hi : i.1 < Np) (ha : Np ≤ a.1) :
    0 < ε a - ε i :=
  sub_pos.mpr (hH.1 (Fin.mk_lt_mk.mpr (lt_of_lt_of_le hi ha)))

/-- Under Assumption `(H)`, the `Np (Nb - Np)` single-excitation gaps
`\varepsilon_a - \varepsilon_i` (`i < Np \le a`) are pairwise distinct. -/
theorem single_gap_injective {Np Nb : ℕ} {ε : Fin Nb → ℝ}
    (hH : HasNonDegenerateOrbitalSums Np Nb ε) (hNp : Np ≤ Nb)
    {i₁ a₁ i₂ a₂ : Fin Nb} (hi₁ : i₁.1 < Np) (ha₁ : Np ≤ a₁.1)
    (hi₂ : i₂.1 < Np) (ha₂ : Np ≤ a₂.1)
    (hgap : ε a₁ - ε i₁ = ε a₂ - ε i₂) :
    i₁ = i₂ ∧ a₁ = a₂ := by
  classical
  let s₀ : Finset (Fin Nb) := Finset.univ.filter fun k : Fin Nb ↦ k.1 < Np
  have hs₀_mem : ∀ k : Fin Nb, k ∈ s₀ ↔ k.1 < Np := fun k ↦ by simp [s₀]
  have hs₀_card : s₀.card = Np := by
    have heq : s₀ = Finset.map ⟨fun k : Fin Np ↦ ⟨k.1, lt_of_lt_of_le k.2 hNp⟩,
        fun x y h ↦ Fin.ext (Fin.mk.inj h)⟩ Finset.univ := by
      ext k
      simp only [hs₀_mem, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [heq, Finset.card_map, Finset.card_fin]
  have hi₁_mem : i₁ ∈ s₀ := (hs₀_mem i₁).mpr hi₁
  have hi₂_mem : i₂ ∈ s₀ := (hs₀_mem i₂).mpr hi₂
  have ha₁_nmem : a₁ ∉ s₀ := fun h ↦ not_lt_of_ge ha₁ ((hs₀_mem a₁).mp h)
  have ha₂_nmem : a₂ ∉ s₀ := fun h ↦ not_lt_of_ge ha₂ ((hs₀_mem a₂).mp h)
  have ha₁_nmem' : a₁ ∉ s₀.erase i₁ := fun h ↦ ha₁_nmem (Finset.mem_of_mem_erase h)
  have ha₂_nmem' : a₂ ∉ s₀.erase i₂ := fun h ↦ ha₂_nmem (Finset.mem_of_mem_erase h)
  let s₁ := insert a₁ (s₀.erase i₁)
  let s₂ := insert a₂ (s₀.erase i₂)
  have hcard₁ : s₁.card = Np := by
    rw [Finset.card_insert_of_notMem ha₁_nmem', Finset.card_erase_of_mem hi₁_mem, hs₀_card,
      Nat.sub_add_cancel (Nat.one_le_of_lt hi₁)]
  have hcard₂ : s₂.card = Np := by
    rw [Finset.card_insert_of_notMem ha₂_nmem', Finset.card_erase_of_mem hi₂_mem, hs₀_card,
      Nat.sub_add_cancel (Nat.one_le_of_lt hi₂)]
  have hsum₁ : (∑ p ∈ s₁, ε p) = (∑ p ∈ s₀, ε p) + (ε a₁ - ε i₁) := by
    rw [Finset.sum_insert ha₁_nmem']
    have her := Finset.add_sum_erase s₀ ε hi₁_mem
    linarith
  have hsum₂ : (∑ p ∈ s₂, ε p) = (∑ p ∈ s₀, ε p) + (ε a₂ - ε i₂) := by
    rw [Finset.sum_insert ha₂_nmem']
    have her := Finset.add_sum_erase s₀ ε hi₂_mem
    linarith
  have hs_eq : s₁ = s₂ := hH.2 hcard₁ hcard₂ (by linarith)
  have ha_eq : a₁ = a₂ := by
    have hmem : a₁ ∈ s₂ := hs_eq ▸ Finset.mem_insert_self a₁ (s₀.erase i₁)
    rcases Finset.mem_insert.mp hmem with h | h
    · exact h
    · exact False.elim (ha₁_nmem (Finset.mem_of_mem_erase h))
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    have hmem : i₂ ∈ s₁ := by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_erase.mpr ⟨Ne.symm hne, hi₂_mem⟩
    rw [hs_eq] at hmem
    rcases Finset.mem_insert.mp hmem with h | h
    · exact not_lt_of_ge ha₂ (h ▸ hi₂)
    · exact (Finset.mem_erase.mp h).1 rfl
  exact ⟨hi_eq, ha_eq⟩

end HasNonDegenerateOrbitalSums

end Papers.arxiv_2506_16420

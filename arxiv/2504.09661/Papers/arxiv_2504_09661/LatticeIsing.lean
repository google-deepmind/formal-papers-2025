module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Shared Lattice Ising Models and van der Waerden High-Temperature Expansion

Shared canonical lattice spin definitions and the van der Waerden closed-polygon expansion for the
formalization of "Ising 100: review of solutions" (`arXiv:2504.09661v1`). All spin systems are
built on `ProbabilityTheory.isingSpin`, `ProbabilityTheory.isingHamiltonian`, and
`ProbabilityTheory.isingPartition` from `PaperLib.Probability.StatisticalMechanics.IsingModel`.

## Main declarations
- `exp_mul_isingSpin`, `exp_mul_isingSpin_mul`: hyperbolic identities for Ising spin Boltzmann
  factors $\exp(K \sigma)$ and $\exp(K \sigma_1 \sigma_2)$.
- `chainOpenCoupling`, `chainClosedCoupling`, `chainClosedEnergy`, `chainClosedPartition`:
  1D open chain and periodic ring Ising models, with exact bridges to
  `ProbabilityTheory.isingHamiltonian` and `ProbabilityTheory.isingPartition`.
- `torusEnergy`, `torusPartition`, `torusCoupling`, `torusPartition_eq_isingPartition`:
  2D toroidal square-lattice Ising model on `Fin m × Fin n` and its bridge to
  `ProbabilityTheory.isingPartition`.
- `TorusEdge`, `torusVertexDeg`, `IsClosedPolygon`, `horizBondCount`, `vertBondCount`,
  `torusPartition_highTemp_expansion`: exact van der Waerden high-temperature closed-polygon
  expansion on any `m × n` torus.

## Source correspondence
- Section 2 (`chapter:2`, eq. 203), Section 3 (`chapter:3`, eqs. 1813–1842), Section 5
  (`chapter:5`, eqs. 3141–3151), Appendix 1 (`chapter:8`, eqs. 6396–6444), Appendix 2
  (`chapter:9`, eqs. 6894–6916) of `arXiv:2504.09661v1`.

## Formalization notes
None in this shared lattice foundation module; section-specific discrepancies are documented in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_09661

open Real ProbabilityTheory
open scoped Matrix

/-! ### 1. Spin Algebra & Canonical Lattice Coupling Matrices -/

/-- The hyperbolic expansion of $\exp(K \sigma)$ for an Ising spin $\sigma \in \{-1, 1\}$. -/
theorem exp_mul_isingSpin (K : ℝ) (b : Bool) :
    Real.exp (K * isingSpin b) = Real.cosh K * (1 + Real.tanh K * isingSpin b) := by
  have hpos : Real.exp K + Real.exp (-K) ≠ 0 := by positivity
  cases b <;>
    simp only [isingSpin_true, isingSpin_false, mul_one, mul_neg,
      Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq] <;>
    (field_simp [hpos]; ring)

/-- The hyperbolic expansion of $\exp(K \sigma_1 \sigma_2)$ for two Ising spins
$\sigma_1, \sigma_2 \in \{-1, 1\}$. -/
theorem exp_mul_isingSpin_mul (K : ℝ) (a b : Bool) :
    Real.exp (K * (isingSpin a * isingSpin b)) =
      Real.cosh K * (1 + Real.tanh K * (isingSpin a * isingSpin b)) := by
  have hpos : Real.exp K + Real.exp (-K) ≠ 0 := by positivity
  cases a <;> cases b <;>
    simp only [isingSpin_true, isingSpin_false, mul_one, mul_neg, neg_neg,
      Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq] <;>
    (field_simp [hpos]; ring)

/-- The symmetric nearest-neighbor coupling matrix of the open 1D Ising chain on `Fin n` with
uniform coupling constant `J`. -/
def chainOpenCoupling (n : ℕ) (J : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.val + 1 = j.val ∨ j.val + 1 = i.val then J else 0

/-- Definitional entry formula for `chainOpenCoupling`. -/
@[simp, grind =]
theorem chainOpenCoupling_apply (n : ℕ) (J : ℝ) (i j : Fin n) :
    chainOpenCoupling n J i j = if i.val + 1 = j.val ∨ j.val + 1 = i.val then J else 0 := by
  rfl

/-- Symmetry of the open 1D chain coupling matrix. -/
theorem chainOpenCoupling_transpose (n : ℕ) (J : ℝ) :
    (chainOpenCoupling n J)ᵀ = chainOpenCoupling n J := by
  ext i j
  simp [chainOpenCoupling_apply, or_comm]

/-- Explicit nearest-neighbor Hamiltonian of the open 1D Ising chain on `Fin (n + 1)` evaluated via
`ProbabilityTheory.isingHamiltonian`. -/
theorem isingHamiltonian_chainOpenCoupling (n : ℕ) (J h : ℝ) (σ : Fin (n + 1) → Bool) :
    isingHamiltonian (chainOpenCoupling (n + 1) J) (fun _ ↦ h) σ =
      -J * ∑ i : Fin n, isingSpin (σ i.castSucc) * isingSpin (σ i.succ) -
        h * ∑ i : Fin (n + 1), isingSpin (σ i) := by
  rw [isingHamiltonian_def]
  have hfield : ∑ i : Fin (n + 1), h * isingSpin (σ i) = h * ∑ i : Fin (n + 1), isingSpin (σ i) :=
    (Finset.mul_sum ..).symm
  rw [hfield]
  suffices hpair :
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        chainOpenCoupling (n + 1) J i j * isingSpin (σ i) * isingSpin (σ j) =
      2 * (J * ∑ i : Fin n, isingSpin (σ i.castSucc) * isingSpin (σ i.succ)) by
    rw [hpair]; ring
  have hsplit : ∀ i j : Fin (n + 1),
      chainOpenCoupling (n + 1) J i j * isingSpin (σ i) * isingSpin (σ j) =
      (if i.val + 1 = j.val then J * isingSpin (σ i) * isingSpin (σ j) else 0) +
      (if j.val + 1 = i.val then J * isingSpin (σ i) * isingSpin (σ j) else 0) := by
    intro i j
    simp only [chainOpenCoupling_apply]
    by_cases h1 : i.val + 1 = j.val
    · have h2 : ¬(j.val + 1 = i.val) := by omega
      simp [h1, h2]
    · by_cases h2 : j.val + 1 = i.val <;> simp [h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsymm :
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if j.val + 1 = i.val then J * isingSpin (σ i) * isingSpin (σ j) else 0) =
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if i.val + 1 = j.val then J * isingSpin (σ i) * isingSpin (σ j) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hsymm, ← two_mul]
  congr 1
  rw [Finset.mul_sum, Fin.sum_univ_castSucc]
  have hlast : (∑ j : Fin (n + 1),
      if (Fin.last n).val + 1 = j.val then
        J * isingSpin (σ (Fin.last n)) * isingSpin (σ j) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hlt : j.val < n + 1 := j.isLt
    have hne : n + 1 ≠ j.val := by omega
    simp [hne]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i.succ]
  · simp [mul_assoc]
  · intro j _ hj
    have hne : i.val + 1 ≠ j.val := fun hval ↦
      hj (Fin.ext (by simpa [Fin.val_succ] using hval.symm))
    simp [hne]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- The periodic next-index map $i \mapsto (i + 1) \bmod N$ on `Fin N`. -/
@[expose] def finNext {N : ℕ} (i : Fin N) : Fin N :=
  ⟨(i.val + 1) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩

/-- Coordinate value of `finNext`. -/
@[simp, grind =]
theorem finNext_val {N : ℕ} (i : Fin N) : (finNext i).val = (i.val + 1) % N := by
  rfl

/-- `finNext` is a bijection on `Fin N`. -/
theorem finNext_bijective (N : ℕ) : Function.Bijective (@finNext N) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro i j h
  have hval : (i.val + 1) % N = (j.val + 1) % N := congrArg Fin.val h
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  by_cases hi1 : i.val + 1 < N <;> by_cases hj1 : j.val + 1 < N
  · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hval; omega
  · have hjeq : j.val + 1 = N := by omega
    rw [Nat.mod_eq_of_lt hi1, hjeq, Nat.mod_self] at hval; omega
  · have hieq : i.val + 1 = N := by omega
    rw [hieq, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hval; omega
  · omega

/-- The symmetric nearest-neighbor coupling matrix of the closed 1D Ising ring on `Fin N`
(matches the ring Hamiltonian with one bond per pair for $N \ge 3$). -/
def chainClosedCoupling (N : ℕ) (J : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if finNext i = j ∨ finNext j = i then J else 0

/-- Definitional entry formula for `chainClosedCoupling`. -/
@[simp, grind =]
theorem chainClosedCoupling_apply (N : ℕ) (J : ℝ) (i j : Fin N) :
    chainClosedCoupling N J i j = if finNext i = j ∨ finNext j = i then J else 0 := by
  rfl

/-- The exact periodic energy $E(\sigma) = -J \sum_{i=0}^{N-1} \sigma_i \sigma_{i+1 \bmod N} -
h \sum_{i=0}^{N-1} \sigma_i$ of a closed 1D Ising ring on `Fin N` (valid for all $N \ge 1$). -/
def chainClosedEnergy (N : ℕ) (J h : ℝ) (σ : Fin N → Bool) : ℝ :=
  -J * ∑ i : Fin N, isingSpin (σ i) * isingSpin (σ (finNext i)) -
    h * ∑ i : Fin N, isingSpin (σ i)

/-- Definitional formula for `chainClosedEnergy`. -/
theorem chainClosedEnergy_def (N : ℕ) (J h : ℝ) (σ : Fin N → Bool) :
    chainClosedEnergy N J h σ =
      -J * ∑ i : Fin N, isingSpin (σ i) * isingSpin (σ (finNext i)) -
        h * ∑ i : Fin N, isingSpin (σ i) := by
  rfl

/-- The exact partition function $Z_N = \sum_{\sigma} \exp(-\beta E(\sigma))$ of a closed 1D Ising
ring on `Fin N`. -/
noncomputable def chainClosedPartition (N : ℕ) (β J h : ℝ) : ℝ :=
  ∑ σ : Fin N → Bool, Real.exp (-β * chainClosedEnergy N J h σ)

/-- Definitional formula for `chainClosedPartition`. -/
theorem chainClosedPartition_def (N : ℕ) (β J h : ℝ) :
    chainClosedPartition N β J h =
      ∑ σ : Fin N → Bool, Real.exp (-β * chainClosedEnergy N J h σ) := by
  rfl

/-- For $N \ge 3$, `chainClosedEnergy` coincides identically with
`ProbabilityTheory.isingHamiltonian (chainClosedCoupling N J) (fun _ ↦ h)`. -/
theorem isingHamiltonian_chainClosedCoupling {N : ℕ} (hN : 3 ≤ N) (J h : ℝ)
    (σ : Fin N → Bool) :
    isingHamiltonian (chainClosedCoupling N J) (fun _ ↦ h) σ =
      chainClosedEnergy N J h σ := by
  rw [isingHamiltonian_def, chainClosedEnergy_def]
  have hfield : ∑ i : Fin N, h * isingSpin (σ i) = h * ∑ i : Fin N, isingSpin (σ i) :=
    (Finset.mul_sum ..).symm
  rw [hfield]
  suffices hpair :
      ∑ i : Fin N, ∑ j : Fin N,
        chainClosedCoupling N J i j * isingSpin (σ i) * isingSpin (σ j) =
      2 * (J * ∑ i : Fin N, isingSpin (σ i) * isingSpin (σ (finNext i))) by
    rw [hpair]; ring
  have hdisj : ∀ i j : Fin N, ¬(finNext i = j ∧ finNext j = i) := by
    intro i j ⟨h1, h2⟩
    have h1v : (i.val + 1) % N = j.val := congrArg Fin.val h1
    have h2v : (j.val + 1) % N = i.val := congrArg Fin.val h2
    have hmod : (i.val + 2) % N = i.val := by
      calc (i.val + 2) % N = ((i.val + 1) + 1) % N := rfl
        _ = ((i.val + 1) % N + 1) % N := (Nat.mod_add_mod (i.val + 1) N 1).symm
        _ = (j.val + 1) % N := by rw [h1v]
        _ = i.val := h2v
    have hi := i.isLt
    by_cases hlt : i.val + 2 < N
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · have hsub : i.val + 2 - N < N := by omega
      have hmod2 : (i.val + 2) % N = i.val + 2 - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
      rw [hmod2] at hmod; omega
  have hsplit : ∀ i j : Fin N,
      chainClosedCoupling N J i j * isingSpin (σ i) * isingSpin (σ j) =
      (if finNext i = j then J * isingSpin (σ i) * isingSpin (σ j) else 0) +
      (if finNext j = i then J * isingSpin (σ i) * isingSpin (σ j) else 0) := by
    intro i j
    simp only [chainClosedCoupling_apply]
    by_cases h1 : finNext i = j
    · have h2 : ¬(finNext j = i) := fun h2 ↦ hdisj i j ⟨h1, h2⟩
      simp [h1, h2]
    · by_cases h2 : finNext j = i <;> simp [h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsymm :
      (∑ i : Fin N, ∑ j : Fin N,
        if finNext j = i then J * isingSpin (σ i) * isingSpin (σ j) else 0) =
      (∑ i : Fin N, ∑ j : Fin N,
        if finNext i = j then J * isingSpin (σ i) * isingSpin (σ j) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hsymm, ← two_mul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (finNext i)]
  · simp [mul_assoc]
  · intro j _ hj; simp [Ne.symm hj]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- For $N \ge 3$, `chainClosedPartition` equals the canonical
`ProbabilityTheory.isingPartition`. -/
theorem chainClosedPartition_eq_isingPartition {N : ℕ} (hN : 3 ≤ N) (β J h : ℝ) :
    chainClosedPartition N β J h =
      isingPartition β (chainClosedCoupling N J) (fun _ ↦ h) := by
  classical
  rw [chainClosedPartition_def, isingPartition_def]
  have hfin : @Finset.univ (Fin N → Bool) (Fintype.ofFinite (Fin N → Bool)) = Finset.univ := by
    ext σ; simp
  rw [hfin]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [isingBoltzmannWeight_def, isingHamiltonian_chainClosedCoupling hN]

/-- The 2D toroidal Ising Hamiltonian on `Fin m × Fin n` with horizontal coupling `J₁` (along the
second coordinate) and vertical coupling `J₂` (along the first coordinate), zero magnetic field. -/
def torusEnergy (m n : ℕ) (J₁ J₂ : ℝ) (σ : Fin m × Fin n → Bool) : ℝ :=
  -J₁ * ∑ p : Fin m × Fin n, isingSpin (σ p) * isingSpin (σ (p.1, finNext p.2)) -
    J₂ * ∑ p : Fin m × Fin n, isingSpin (σ p) * isingSpin (σ (finNext p.1, p.2))

/-- Definitional formula for `torusEnergy`. -/
theorem torusEnergy_def (m n : ℕ) (J₁ J₂ : ℝ) (σ : Fin m × Fin n → Bool) :
    torusEnergy m n J₁ J₂ σ =
      -J₁ * ∑ p : Fin m × Fin n, isingSpin (σ p) * isingSpin (σ (p.1, finNext p.2)) -
        J₂ * ∑ p : Fin m × Fin n, isingSpin (σ p) * isingSpin (σ (finNext p.1, p.2)) := by
  rfl

/-- The 2D toroidal Ising partition function $Z_{m,n}(K_1, K_2)$ with dimensionless couplings
$K_1 = \beta J_1$ (horizontal) and $K_2 = \beta J_2$ (vertical). -/
noncomputable def torusPartition (m n : ℕ) (K₁ K₂ : ℝ) : ℝ :=
  ∑ σ : Fin m × Fin n → Bool,
    Real.exp (K₁ * ∑ p : Fin m × Fin n, isingSpin (σ p) * isingSpin (σ (p.1, finNext p.2)) +
      K₂ * ∑ p : Fin m × Fin n, isingSpin (σ p) * isingSpin (σ (finNext p.1, p.2)))

/-- Definitional formula for `torusPartition`. -/
theorem torusPartition_def (m n : ℕ) (K₁ K₂ : ℝ) :
    torusPartition m n K₁ K₂ =
      ∑ σ : Fin m × Fin n → Bool,
        Real.exp (K₁ * ∑ p : Fin m × Fin n, isingSpin (σ p) * isingSpin (σ (p.1, finNext p.2)) +
          K₂ * ∑ p : Fin m × Fin n, isingSpin (σ p) * isingSpin (σ (finNext p.1, p.2))) := by
  rfl

/-- The symmetric coupling matrix of the 2D toroidal square lattice on `Fin m × Fin n`. -/
def torusCoupling (m n : ℕ) (J₁ J₂ : ℝ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  Matrix.of fun p q ↦
    (if p.1 = q.1 ∧ (finNext p.2 = q.2 ∨ finNext q.2 = p.2) then J₁ else 0) +
    (if p.2 = q.2 ∧ (finNext p.1 = q.1 ∨ finNext q.1 = p.1) then J₂ else 0)

/-- Entry formula for `torusCoupling`. -/
@[simp, grind =]
theorem torusCoupling_apply (m n : ℕ) (J₁ J₂ : ℝ) (p q : Fin m × Fin n) :
    torusCoupling m n J₁ J₂ p q =
      (if p.1 = q.1 ∧ (finNext p.2 = q.2 ∨ finNext q.2 = p.2) then J₁ else 0) +
      (if p.2 = q.2 ∧ (finNext p.1 = q.1 ∨ finNext q.1 = p.1) then J₂ else 0) := by
  rfl

/-- For $m \ge 3$ and $n \ge 3$, `torusPartition m n (β * J₁) (β * J₂)` equals the canonical
`ProbabilityTheory.isingPartition β (torusCoupling m n J₁ J₂) 0`. -/
theorem torusPartition_eq_isingPartition {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (β J₁ J₂ : ℝ) :
    torusPartition m n (β * J₁) (β * J₂) =
      isingPartition β (torusCoupling m n J₁ J₂) 0 := by
  classical
  rw [torusPartition_def, isingPartition_def]
  have hfin :
      @Finset.univ (Fin m × Fin n → Bool) (Fintype.ofFinite (Fin m × Fin n → Bool)) =
        Finset.univ := by
    ext σ; simp
  rw [hfin]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [isingBoltzmannWeight_def, isingHamiltonian_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  congr 1
  have hrow : ∀ r : Fin m,
      ∑ c₁ : Fin n, ∑ c₂ : Fin n,
        chainClosedCoupling n J₁ c₁ c₂ * isingSpin (σ (r, c₁)) * isingSpin (σ (r, c₂)) =
      2 * (J₁ * ∑ c : Fin n, isingSpin (σ (r, c)) * isingSpin (σ (r, finNext c))) := by
    intro r
    have h1 := isingHamiltonian_chainClosedCoupling hn J₁ 0 (fun c ↦ σ (r, c))
    rw [isingHamiltonian_def, chainClosedEnergy_def] at h1
    simp only [zero_mul, Finset.sum_const_zero, sub_zero] at h1
    linarith
  have hcol : ∀ c : Fin n,
      ∑ r₁ : Fin m, ∑ r₂ : Fin m,
        chainClosedCoupling m J₂ r₁ r₂ * isingSpin (σ (r₁, c)) * isingSpin (σ (r₂, c)) =
      2 * (J₂ * ∑ r : Fin m, isingSpin (σ (r, c)) * isingSpin (σ (finNext r, c))) := by
    intro c
    have h1 := isingHamiltonian_chainClosedCoupling hm J₂ 0 (fun r ↦ σ (r, c))
    rw [isingHamiltonian_def, chainClosedEnergy_def] at h1
    simp only [zero_mul, Finset.sum_const_zero, sub_zero] at h1
    linarith
  have hsum :
      ∑ p : Fin m × Fin n, ∑ q : Fin m × Fin n,
        torusCoupling m n J₁ J₂ p q * isingSpin (σ p) * isingSpin (σ q) =
      2 * (J₁ * ∑ p : Fin m × Fin n, isingSpin (σ p) * isingSpin (σ (p.1, finNext p.2)) +
        J₂ * ∑ p : Fin m × Fin n, isingSpin (σ p) * isingSpin (σ (finNext p.1, p.2))) := by
    simp_rw [torusCoupling_apply, add_mul, Finset.sum_add_distrib]
    have hA :
        (∑ p : Fin m × Fin n, ∑ q : Fin m × Fin n,
          (if p.1 = q.1 ∧ (finNext p.2 = q.2 ∨ finNext q.2 = p.2) then J₁ else 0) *
            isingSpin (σ p) * isingSpin (σ q)) =
        2 * (J₁ * ∑ p : Fin m × Fin n,
          isingSpin (σ p) * isingSpin (σ (p.1, finNext p.2))) := by
      simp_rw [Fintype.sum_prod_type]
      have hinner : ∀ r : Fin m,
          ∑ c₁ : Fin n, ∑ r' : Fin m, ∑ c₂ : Fin n,
            (if r = r' ∧ (finNext c₁ = c₂ ∨ finNext c₂ = c₁) then J₁ else 0) *
              isingSpin (σ (r, c₁)) * isingSpin (σ (r', c₂)) =
          2 * (J₁ * ∑ c : Fin n, isingSpin (σ (r, c)) * isingSpin (σ (r, finNext c))) := by
        intro r
        rw [← hrow r]
        refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
        rw [Finset.sum_eq_single r]
        · refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
          simp [chainClosedCoupling_apply]
        · intro r' _ hr'
          apply Finset.sum_eq_zero
          intro c₂ _
          simp [Ne.symm hr']
        · intro habs; exact absurd (Finset.mem_univ _) habs
      simp_rw [hinner, ← Finset.mul_sum]
    have hB :
        (∑ p : Fin m × Fin n, ∑ q : Fin m × Fin n,
          (if p.2 = q.2 ∧ (finNext p.1 = q.1 ∨ finNext q.1 = p.1) then J₂ else 0) *
            isingSpin (σ p) * isingSpin (σ q)) =
        2 * (J₂ * ∑ p : Fin m × Fin n,
          isingSpin (σ p) * isingSpin (σ (finNext p.1, p.2))) := by
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hinner : ∀ c : Fin n,
          ∑ r₁ : Fin m, ∑ r₂ : Fin m, ∑ c₂ : Fin n,
            (if c = c₂ ∧ (finNext r₁ = r₂ ∨ finNext r₂ = r₁) then J₂ else 0) *
              isingSpin (σ (r₁, c)) * isingSpin (σ (r₂, c₂)) =
          2 * (J₂ * ∑ r : Fin m, isingSpin (σ (r, c)) * isingSpin (σ (finNext r, c))) := by
        intro c
        rw [← hcol c]
        refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
        rw [Finset.sum_eq_single c]
        · simp [chainClosedCoupling_apply]
        · intro c₂ _ hc₂; simp [Ne.symm hc₂]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      simp_rw [hinner, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hA, hB]; ring
  rw [hsum]; ring

/-! ### 2. van der Waerden High-Temperature Closed-Polygon Expansion -/

/-- The oriented edge set of the 2D `m × n` torus: `Sum.inl p` is the horizontal bond from `p` to
`(p.1, finNext p.2)` and `Sum.inr p` is the vertical bond from `p` to `(finNext p.1, p.2)`. -/
abbrev TorusEdge (m n : ℕ) : Type := (Fin m × Fin n) ⊕ (Fin m × Fin n)

/-- The number of incident bonds in an edge subset `E` at vertex `v` on the `m × n` torus. -/
@[expose] def torusVertexDeg {m n : ℕ} (E : Finset (TorusEdge m n)) (v : Fin m × Fin n) : ℕ :=
  (if Sum.inl v ∈ E then 1 else 0) +
  (if ∃ c : Fin n, finNext c = v.2 ∧ Sum.inl (v.1, c) ∈ E then 1 else 0) +
  (if Sum.inr v ∈ E then 1 else 0) +
  (if ∃ r : Fin m, finNext r = v.1 ∧ Sum.inr (r, v.2) ∈ E then 1 else 0)

/-- Predicate stating that every vertex of the `m × n` torus has even degree in `E` (a closed
Eulerian polygon configuration). -/
@[expose] def IsClosedPolygon {m n : ℕ} (E : Finset (TorusEdge m n)) : Prop :=
  ∀ v : Fin m × Fin n, Even (torusVertexDeg E v)

/-- Decidability of the closed-polygon predicate on finite torus edge subsets. -/
instance instDecidableIsClosedPolygon {m n : ℕ} (E : Finset (TorusEdge m n)) :
    Decidable (IsClosedPolygon E) := by
  unfold IsClosedPolygon
  infer_instance

/-- Number of horizontal bonds in a torus edge subset `E`. -/
@[expose] def horizBondCount {m n : ℕ} (E : Finset (TorusEdge m n)) : ℕ :=
  (E.filter fun e ↦ e.isLeft = true).card

/-- Number of vertical bonds in a torus edge subset `E`. -/
@[expose] def vertBondCount {m n : ℕ} (E : Finset (TorusEdge m n)) : ℕ :=
  (E.filter fun e ↦ e.isRight = true).card

private lemma sum_prod_isingSpin_pow {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ) :
    (∑ σ : V → Bool, ∏ v : V, isingSpin (σ v) ^ d v) =
      if ∀ v : V, Even (d v) then (2 : ℝ) ^ Fintype.card V else 0 := by
  classical
  have hprod :
      (∑ σ : V → Bool, ∏ v : V, isingSpin (σ v) ^ d v) =
        ∏ v : V, ∑ b : Bool, isingSpin b ^ d v := by
    simpa using (Fintype.prod_sum (fun (v : V) (b : Bool) ↦ isingSpin b ^ d v)).symm
  rw [hprod]
  have hfactor : ∀ v : V, ∑ b : Bool, isingSpin b ^ d v = if Even (d v) then 2 else 0 := by
    intro v
    rw [Fintype.sum_bool]
    simp only [isingSpin_true, isingSpin_false, one_pow]
    by_cases he : Even (d v)
    · rw [he.neg_one_pow]; norm_num [he]
    · rw [Nat.not_even_iff_odd] at he
      rw [he.neg_one_pow]
      have hne : ¬Even (d v) := Nat.not_even_iff_odd.mpr he
      norm_num [hne]
  simp_rw [hfactor]
  by_cases hall : ∀ v : V, Even (d v)
  · simp [hall, Finset.prod_const]
  · simp only [hall, ↓reduceIte]
    push Not at hall
    obtain ⟨v₀, hv₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hv₀])

/-- **van der Waerden high-temperature expansion**: for any $m, n \ge 1$ and couplings $K_1, K_2$,
$$Z_{m,n}(K_1, K_2) = (2\cosh K_1 \cosh K_2)^{mn} \sum_{\substack{E \subseteq E(\mathbb{T}_{m,n})
\\ \text{closed polygon}}} (\tanh K_1)^{|E_h|} (\tanh K_2)^{|E_v|}.$$ -/
theorem torusPartition_highTemp_expansion (m n : ℕ) (K₁ K₂ : ℝ) :
    torusPartition m n K₁ K₂ =
      (2 * Real.cosh K₁ * Real.cosh K₂) ^ (m * n) *
        ∑ E : Finset (TorusEdge m n),
          if IsClosedPolygon E then
            Real.tanh K₁ ^ horizBondCount E * Real.tanh K₂ ^ vertBondCount E
          else 0 := by
  classical
  rw [torusPartition_def]
  have hexp_prod : ∀ σ : Fin m × Fin n → Bool,
      Real.exp (K₁ * ∑ p : Fin m × Fin n, isingSpin (σ p) * isingSpin (σ (p.1, finNext p.2)) +
        K₂ * ∑ p : Fin m × Fin n, isingSpin (σ p) * isingSpin (σ (finNext p.1, p.2))) =
      (Real.cosh K₁ * Real.cosh K₂) ^ (m * n) *
        ∏ e : TorusEdge m n, (1 + match e with
          | Sum.inl p => Real.tanh K₁ * (isingSpin (σ p) * isingSpin (σ (p.1, finNext p.2)))
          | Sum.inr p => Real.tanh K₂ * (isingSpin (σ p) * isingSpin (σ (finNext p.1, p.2)))) := by
    intro σ
    rw [Real.exp_add, Finset.mul_sum, Finset.mul_sum, Real.exp_sum, Real.exp_sum]
    simp_rw [exp_mul_isingSpin_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [Fintype.prod_sum_type, mul_pow]
    ring
  simp_rw [hexp_prod, ← Finset.mul_sum]
  have hexpand : ∀ σ : Fin m × Fin n → Bool,
      ∏ e : TorusEdge m n, (1 + match e with
          | Sum.inl p => Real.tanh K₁ * (isingSpin (σ p) * isingSpin (σ (p.1, finNext p.2)))
          | Sum.inr p => Real.tanh K₂ * (isingSpin (σ p) * isingSpin (σ (finNext p.1, p.2)))) =
      ∑ E : Finset (TorusEdge m n),
        (Real.tanh K₁ ^ horizBondCount E * Real.tanh K₂ ^ vertBondCount E) *
          ∏ v : Fin m × Fin n, isingSpin (σ v) ^ torusVertexDeg E v := by
    intro σ
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    have hsplitE :
        ∏ e ∈ E, (match e with
            | Sum.inl p => Real.tanh K₁ * (isingSpin (σ p) * isingSpin (σ (p.1, finNext p.2)))
            | Sum.inr p => Real.tanh K₂ * (isingSpin (σ p) * isingSpin (σ (finNext p.1, p.2)))) =
        (∏ e ∈ E, match e with | Sum.inl _ => Real.tanh K₁ | Sum.inr _ => Real.tanh K₂) *
        (∏ e ∈ E, match e with
            | Sum.inl p => isingSpin (σ p) * isingSpin (σ (p.1, finNext p.2))
            | Sum.inr p => isingSpin (σ p) * isingSpin (σ (finNext p.1, p.2))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      cases e <;> rfl
    rw [hsplitE]
    congr 1
    · rw [← Finset.prod_filter_mul_prod_filter_not E (fun e ↦ e.isLeft = true)]
      have hL : (∏ e ∈ E.filter (fun e ↦ e.isLeft = true),
          match e with | Sum.inl _ => Real.tanh K₁ | Sum.inr _ => Real.tanh K₂) =
          Real.tanh K₁ ^ horizBondCount E := by
        rw [horizBondCount, ← Finset.prod_const]
        refine Finset.prod_congr rfl fun e he ↦ ?_
        cases e with
        | inl _ => rfl
        | inr _ => simp at he
      have hR : (∏ e ∈ E.filter (fun x ↦ ¬x.isLeft = true),
          match e with | Sum.inl _ => Real.tanh K₁ | Sum.inr _ => Real.tanh K₂) =
          Real.tanh K₂ ^ vertBondCount E := by
        have hfilt : E.filter (fun x ↦ ¬x.isLeft = true) = E.filter (fun x ↦ x.isRight = true) := by
          ext e; cases e <;> simp
        rw [hfilt, vertBondCount, ← Finset.prod_const]
        refine Finset.prod_congr rfl fun e he ↦ ?_
        cases e with
        | inl _ => simp at he
        | inr _ => rfl
      rw [hL, hR]
    · have hprod_ind :
          (∏ e ∈ E, match e with
              | Sum.inl p => isingSpin (σ p) * isingSpin (σ (p.1, finNext p.2))
              | Sum.inr p => isingSpin (σ p) * isingSpin (σ (finNext p.1, p.2))) =
          (∏ p : Fin m × Fin n, if Sum.inl p ∈ E then isingSpin (σ p) else 1) *
          (∏ p : Fin m × Fin n, if Sum.inl p ∈ E then isingSpin (σ (p.1, finNext p.2)) else 1) *
          (∏ p : Fin m × Fin n, if Sum.inr p ∈ E then isingSpin (σ p) else 1) *
          (∏ p : Fin m × Fin n, if Sum.inr p ∈ E then isingSpin (σ (finNext p.1, p.2)) else 1) := by
        have hto_univ :
            (∏ e ∈ E, match e with
                | Sum.inl p => isingSpin (σ p) * isingSpin (σ (p.1, finNext p.2))
                | Sum.inr p => isingSpin (σ p) * isingSpin (σ (finNext p.1, p.2))) =
            ∏ e : TorusEdge m n, if e ∈ E then (match e with
                | Sum.inl p => isingSpin (σ p) * isingSpin (σ (p.1, finNext p.2))
                | Sum.inr p => isingSpin (σ p) * isingSpin (σ (finNext p.1, p.2))) else 1 := by
          rw [← Finset.prod_filter]
          congr 1; ext e; simp
        rw [hto_univ, Fintype.prod_sum_type]
        have hmul1 : ∀ (f g : Fin m × Fin n → ℝ) (P : Fin m × Fin n → Prop) [DecidablePred P],
            (∏ p, if P p then f p * g p else 1) =
            (∏ p, if P p then f p else 1) * (∏ p, if P p then g p else 1) := by
          intro f g P _
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          split_ifs <;> simp
        rw [hmul1, hmul1]
        ring
      rw [hprod_ind]
      have hshiftH :
          (∏ p : Fin m × Fin n, if Sum.inl p ∈ E then isingSpin (σ (p.1, finNext p.2)) else 1) =
          ∏ v : Fin m × Fin n,
            if ∃ c : Fin n, finNext c = v.2 ∧ Sum.inl (v.1, c) ∈ E then isingSpin (σ v) else 1 := by
        let eH : Fin m × Fin n ≃ Fin m × Fin n :=
          Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective finNext (finNext_bijective n))
        refine Fintype.prod_equiv eH _ _ fun p ↦ ?_
        have hiff : Sum.inl p ∈ E ↔
            ∃ c : Fin n, finNext c = (eH p).2 ∧ Sum.inl ((eH p).1, c) ∈ E := by
          constructor
          · intro hp; exact ⟨p.2, rfl, hp⟩
          · rintro ⟨c, hc, hmem⟩
            have hcp : c = p.2 := (finNext_bijective n).1 hc
            subst hcp; exact hmem
        have heq : (p.1, finNext p.2) = eH p := rfl
        rw [heq]
        simp only [← hiff]
      have hshiftV :
          (∏ p : Fin m × Fin n, if Sum.inr p ∈ E then isingSpin (σ (finNext p.1, p.2)) else 1) =
          ∏ v : Fin m × Fin n,
            if ∃ r : Fin m, finNext r = v.1 ∧ Sum.inr (r, v.2) ∈ E then isingSpin (σ v) else 1 := by
        let eV : Fin m × Fin n ≃ Fin m × Fin n :=
          Equiv.prodCongr (Equiv.ofBijective finNext (finNext_bijective m)) (Equiv.refl _)
        refine Fintype.prod_equiv eV _ _ fun p ↦ ?_
        have hiff : Sum.inr p ∈ E ↔
            ∃ r : Fin m, finNext r = (eV p).1 ∧ Sum.inr (r, (eV p).2) ∈ E := by
          constructor
          · intro hp; exact ⟨p.1, rfl, hp⟩
          · rintro ⟨r, hr, hmem⟩
            have hrp : r = p.1 := (finNext_bijective m).1 hr
            subst hrp; exact hmem
        have heq : (finNext p.1, p.2) = eV p := rfl
        rw [heq]
        simp only [← hiff]
      rw [hshiftH, hshiftV, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      simp only [torusVertexDeg, pow_add]
      split_ifs <;> simp
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hcard : Fintype.card (Fin m × Fin n) = m * n := by simp
  have hinner : ∀ E : Finset (TorusEdge m n),
      (∑ σ : Fin m × Fin n → Bool,
        (Real.tanh K₁ ^ horizBondCount E * Real.tanh K₂ ^ vertBondCount E) *
          ∏ v : Fin m × Fin n, isingSpin (σ v) ^ torusVertexDeg E v) =
      (2 : ℝ) ^ (m * n) *
        if IsClosedPolygon E then
          Real.tanh K₁ ^ horizBondCount E * Real.tanh K₂ ^ vertBondCount E
        else 0 := by
    intro E
    rw [← Finset.mul_sum, sum_prod_isingSpin_pow, hcard]
    change _ = (2 : ℝ) ^ (m * n) *
      if ∀ v : Fin m × Fin n, Even (torusVertexDeg E v) then
        Real.tanh K₁ ^ horizBondCount E * Real.tanh K₂ ^ vertBondCount E
      else 0
    split_ifs <;> ring
  simp_rw [hinner, ← Finset.mul_sum]
  rw [← mul_assoc, ← mul_pow]
  ring

end Papers.arxiv_2504_09661

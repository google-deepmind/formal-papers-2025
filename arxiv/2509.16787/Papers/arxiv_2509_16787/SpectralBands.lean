module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Han, Moises Gomez Solis, "On the
   Ballistic Transport for limit-periodic Jacobi Matrices", arXiv:2509.16787 (v1),
   https://arxiv.org/abs/2509.16787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16787.Floquet
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Spectral.JacobiOperator.Transfer
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Floquet Eigenvalues, Weyl Bounds, and Discriminant Polynomials

Section 2.2, Section 2.3, and Section 3 of Rui Han and Moises Gomez Solis, *On the Ballistic
Transport for limit-periodic Jacobi Matrices* (`arXiv:2509.16787v1`):
- Ascending Floquet eigenvalues $\lambda_{q,0}(\theta) \le \dots \le \lambda_{q,q-1}(\theta)$ of
  $\mathfrak{J}_q(\theta)$, Weyl perturbation bounds, and operator-norm dominance
  $\|\mathfrak{J}_q(\theta)\| \le \|\mathfrak{J}_{a,b}\|$.
- Periodicity $\lambda_{q,k}(\theta + 1) = \lambda_{q,k}(\theta)$ and reflection symmetry
  $\lambda_{q,k}(1 - \theta) = \lambda_{q,k}(\theta)$.
- The Floquet discriminant $\Delta_q(z) = \mathrm{tr} M^{(q)}(z)$ and its real polynomial
  representation $\Delta_q(X) \in \mathbb{R}[X]$.

## Source correspondence

Corresponds to `Ballistic_paper.tex` (`arXiv:2509.16787v1`):
- Section 2.2: `floquetEigenvalue`,
  `floquetEigenvalue_mono`, `floquetEigenvalue_periodic`, `floquetEigenvalue_one_sub`.
- Section 2.3: `floquetDiscriminant`, `dirichletPolyPReal`,
  `dirichletPolyQReal`, `floquetDiscriminantPoly`, `floquetDiscriminant_eq_dirichlet`,
  `floquetDiscriminantPoly_eval`.
- Section 3:
  `norm_floquetMatrix_le_norm_jacobiOperator`, `abs_floquetEigenvalue_sub_le_jacobi_norm`.
-/

public section

noncomputable section

open Filter Topology Complex Polynomial
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2509_16787

/-! ### Ascending Floquet Eigenvalues and Weyl Stability -/

/-- The $k$-th ascending eigenvalue $\lambda_{q,k}(\theta)$ ($0 \le k \le q - 1$) of the Hermitian
$q \times q$ Floquet matrix $\mathfrak{J}_q(\theta)$. -/
@[nolint defsWithUnderscore]
def floquetEigenvalue (q : ℕ) (a b : LInftyReal) (θ : ℝ) (k : Fin q) : ℝ :=
  (isHermitian_floquetMatrix q a b θ).eigenvaluesInc (Fin.cast (Fintype.card_fin q).symm k)

lemma floquetEigenvalue_def (q : ℕ) (a b : LInftyReal) (θ : ℝ) (k : Fin q) :
    floquetEigenvalue q a b θ k =
      (isHermitian_floquetMatrix q a b θ).eigenvaluesInc
        (Fin.cast (Fintype.card_fin q).symm k) := by rfl

/-- Ascending monotonicity $\lambda_{q,j}(\theta) \le \lambda_{q,k}(\theta)$ for $j \le k$. -/
lemma floquetEigenvalue_mono (q : ℕ) (a b : LInftyReal) (θ : ℝ) :
    Monotone (floquetEigenvalue q a b θ) := by
  intro _ _ hjk
  exact (isHermitian_floquetMatrix q a b θ).eigenvaluesInc_mono hjk

/-- Weyl's perturbation bound for Floquet eigenvalues in terms of the matrix difference norm. -/
lemma abs_floquetEigenvalue_sub_le (q : ℕ) (a₁ b₁ a₂ b₂ : LInftyReal) (θ : ℝ) (k : Fin q) :
    |floquetEigenvalue q a₁ b₁ θ k - floquetEigenvalue q a₂ b₂ θ k| ≤
      ‖floquetMatrix q a₁ b₁ θ - floquetMatrix q a₂ b₂ θ‖ := by
  simpa only [floquetEigenvalue, Matrix.IsHermitian.eigenvaluesInc_def] using
    (isHermitian_floquetMatrix q a₁ b₁ θ).abs_eigenvalues₀_sub_le_norm
      (isHermitian_floquetMatrix q a₂ b₂ θ)
      ((Fin.cast (Fintype.card_fin q).symm k).rev)

/-- For any $q$-periodic coefficient pair `(a, b)`, the Euclidean operator norm of the fiber
matrix $\mathfrak{J}_q(\theta)$ is bounded by the $\ell^2(\mathbb{Z})$ operator norm of
$\mathfrak{J}_{a,b}$ uniformly in $\theta \in \mathbb{R}$. -/
theorem norm_floquetMatrix_le_norm_jacobiOperator {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (hp : isPeriodic q a b) (θ : ℝ) :
    ‖floquetMatrix q a b θ‖ ≤ ‖JacobiOperator.jacobiOperator a b‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  have hshift : ∀ (m : ℤ) (p : ℤ), a (m + p * (q : ℤ)) = a m ∧ b (m + p * (q : ℤ)) = b m := by
    intro m p
    induction p using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have hstep := hp.2 (m + (n : ℤ) * (q : ℤ))
      have hidx : m + ((n : ℤ) + 1) * (q : ℤ) = m + (n : ℤ) * (q : ℤ) + (q : ℤ) := by ring
      rw [hidx]; exact ⟨hstep.1.trans ih.1, hstep.2.trans ih.2⟩
    | pred n ih =>
      have hstep := hp.2 (m + (-(n : ℤ) - 1) * (q : ℤ))
      have hidx : m + (-(n : ℤ) - 1) * (q : ℤ) + (q : ℤ) = m + -(n : ℤ) * (q : ℤ) := by ring
      rw [hidx] at hstep; exact ⟨hstep.1.symm.trans ih.1, hstep.2.symm.trans ih.2⟩
  let ψ : ℕ → L2Z := fun N ↦
    ∑ p ∈ Finset.range N, ∑ k : Fin q,
      (floquetPhase ((p : ℝ) * θ) * v.ofLp k) •
        (lp.single (E := fun _ : ℤ ↦ ℂ) 2 ((k.1 : ℤ) + (p : ℤ) * (q : ℤ)) (1 : ℂ))
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hψ_apply (N : ℕ) (m : ℤ) :
      ψ N m =
        if 0 ≤ m ∧ m < (N : ℤ) * (q : ℤ) then
          floquetPhase (((m / (q : ℤ) : ℤ) : ℝ) * θ) *
            v.ofLp ⟨(m % (q : ℤ)).toNat, by
              have hrem0 : 0 ≤ m % (q : ℤ) := Int.emod_nonneg m (ne_of_gt hqZ)
              have hremlt : m % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos m hqZ
              omega⟩
        else 0 := by
    simp only [ψ, lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_single, Finset.sum_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with hm
    · obtain ⟨hm0, hmlt⟩ := hm
      have hp0 : 0 ≤ m / (q : ℤ) := Int.ediv_nonneg hm0 (le_of_lt hqZ)
      have hplt : (m / (q : ℤ)).toNat < N := by
        have h1 : (m / (q : ℤ)) * (q : ℤ) ≤ m := Int.ediv_mul_le m (ne_of_gt hqZ)
        have h2 : (m / (q : ℤ)) < (N : ℤ) := by nlinarith
        omega
      let p₀ : ℕ := (m / (q : ℤ)).toNat
      let k₀ : Fin q := ⟨(m % (q : ℤ)).toNat, by
        have hrem0 : 0 ≤ m % (q : ℤ) := Int.emod_nonneg m (ne_of_gt hqZ)
        have hremlt : m % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos m hqZ
        omega⟩
      have hm_eq : (k₀.1 : ℤ) + (p₀ : ℤ) * (q : ℤ) = m := by
        have hrem0 : 0 ≤ m % (q : ℤ) := Int.emod_nonneg m (ne_of_gt hqZ)
        rw [show (k₀.1 : ℤ) = m % (q : ℤ) from Int.toNat_of_nonneg hrem0,
          show (p₀ : ℤ) = m / (q : ℤ) from Int.toNat_of_nonneg hp0,
          mul_comm, Int.emod_add_mul_ediv]
      rw [Finset.sum_eq_single p₀]
      · rw [Finset.sum_eq_single k₀]
        · split_ifs with hc
          · dsimp only [p₀, k₀]
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hp0]
          · exact absurd hm_eq.symm hc
        · intro k _ hk
          have hne : m ≠ (k.1 : ℤ) + (p₀ : ℤ) * (q : ℤ) := by
            intro heq; apply hk; ext
            have h1 : (k.1 : ℤ) = (k₀.1 : ℤ) := by linarith
            exact_mod_cast h1
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
      · intro p _ hpne
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : m ≠ (k.1 : ℤ) + (p : ℤ) * (q : ℤ) := by
          intro heq
          have hklt : (k.1 : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr k.2
          have hdiv : m / (q : ℤ) = (p : ℤ) := by
            have := congrArg (· / (q : ℤ)) heq
            rw [Int.add_mul_ediv_right _ _ (ne_of_gt hqZ),
              Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) hklt, zero_add] at this
            exact this
          apply hpne
          have hp_eq : (p : ℤ) = (p₀ : ℤ) := by
            rw [← hdiv]; exact (Int.toNat_of_nonneg hp0).symm
          exact_mod_cast hp_eq
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_range.mpr hplt) hmem
    · refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      have hpN : p < N := Finset.mem_range.mp hp
      have hklt : (k.1 : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr k.2
      have hne : m ≠ (k.1 : ℤ) + (p : ℤ) * (q : ℤ) := by
        intro heq; subst heq; apply hm
        refine ⟨add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hqZ)), ?_⟩
        nlinarith [show (p : ℤ) + 1 ≤ (N : ℤ) by exact_mod_cast hpN]
      simp [hne]
  have hψ_block (N : ℕ) (p : ℕ) (hpN : p < N) (k : Fin q) :
      ψ N ((k.1 : ℤ) + (p : ℤ) * (q : ℤ)) = floquetPhase ((p : ℝ) * θ) * v.ofLp k := by
    have hklt : (k.1 : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr k.2
    rw [hψ_apply]
    have hbounds : 0 ≤ (k.1 : ℤ) + (p : ℤ) * (q : ℤ) ∧
        (k.1 : ℤ) + (p : ℤ) * (q : ℤ) < (N : ℤ) * (q : ℤ) := by
      refine ⟨add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hqZ)), ?_⟩
      nlinarith [show (p : ℤ) + 1 ≤ (N : ℤ) by exact_mod_cast hpN]
    simp only [hbounds, and_self, ↓reduceIte]
    have hdiv : ((k.1 : ℤ) + (p : ℤ) * (q : ℤ)) / (q : ℤ) = (p : ℤ) := by
      rw [Int.add_mul_ediv_right _ _ (ne_of_gt hqZ),
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) hklt, zero_add]
    have hmod : ((k.1 : ℤ) + (p : ℤ) * (q : ℤ)) % (q : ℤ) = (k.1 : ℤ) := by
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Nat.cast_nonneg _) hklt]
    simp [hdiv, hmod]
  have hψ_norm_sq (N : ℕ) : ‖ψ N‖ ^ 2 = (N : ℝ) * ‖v‖ ^ 2 := by
    have hnorm := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (ψ N)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
    rw [hnorm]
    let S0 : Finset ℤ := Finset.image
      (fun pk : ℕ × Fin q ↦ (pk.2.1 : ℤ) + (pk.1 : ℤ) * (q : ℤ))
      (Finset.range N ×ˢ Finset.univ)
    have hsupp : ∀ m : ℤ, m ∉ S0 → ‖ψ N m‖ ^ 2 = 0 := by
      intro m hm
      rw [hψ_apply]
      split_ifs with hb
      · exfalso; apply hm
        rw [Finset.mem_image]
        have hp0 : 0 ≤ m / (q : ℤ) := Int.ediv_nonneg hb.1 (le_of_lt hqZ)
        have hplt : (m / (q : ℤ)).toNat < N := by
          have h1 : (m / (q : ℤ)) * (q : ℤ) ≤ m := Int.ediv_mul_le m (ne_of_gt hqZ)
          have h2 : (m / (q : ℤ)) < (N : ℤ) := by nlinarith
          omega
        let k₀ : Fin q := ⟨(m % (q : ℤ)).toNat, by
          have hrem0 : 0 ≤ m % (q : ℤ) := Int.emod_nonneg m (ne_of_gt hqZ)
          have hremlt : m % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos m hqZ
          omega⟩
        refine ⟨((m / (q : ℤ)).toNat, k₀),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hplt, Finset.mem_univ _⟩, ?_⟩
        have hrem0 : 0 ≤ m % (q : ℤ) := Int.emod_nonneg m (ne_of_gt hqZ)
        simp [k₀, Int.toNat_of_nonneg hrem0, Int.toNat_of_nonneg hp0,
          mul_comm, Int.emod_add_mul_ediv]
      · simp
    have hinj : Set.InjOn (fun pk : ℕ × Fin q ↦ (pk.2.1 : ℤ) + (pk.1 : ℤ) * (q : ℤ))
        (Finset.range N ×ˢ Finset.univ : Finset (ℕ × Fin q)) := by
      intro ⟨p₁, k₁⟩ _ ⟨p₂, k₂⟩ _ heq
      dsimp only at heq
      have hk₁ : (k₁.1 : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr k₁.2
      have hk₂ : (k₂.1 : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr k₂.2
      have hp_eq : p₁ = p₂ := by
        have := congrArg (· / (q : ℤ)) heq
        rw [Int.add_mul_ediv_right _ _ (ne_of_gt hqZ),
          Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) hk₁,
          Int.add_mul_ediv_right _ _ (ne_of_gt hqZ),
          Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) hk₂, zero_add, zero_add] at this
        exact_mod_cast this
      subst hp_eq
      have hk_eq_z : (k₁.1 : ℤ) = (k₂.1 : ℤ) := by linarith
      have hk_eq : k₁ = k₂ := Fin.ext (by exact_mod_cast hk_eq_z)
      subst hk_eq; rfl
    rw [tsum_eq_sum hsupp, Finset.sum_image hinj, Finset.sum_product]
    have hterm : ∀ p ∈ Finset.range N, ∀ k : Fin q,
        ‖ψ N ((k.1 : ℤ) + (p : ℤ) * (q : ℤ))‖ ^ 2 = ‖v.ofLp k‖ ^ 2 := by
      intro p hpN k
      rw [hψ_block N p (Finset.mem_range.mp hpN) k, norm_mul, norm_floquetPhase, one_mul]
    simp_rw [Finset.sum_congr rfl fun p hpN ↦ Finset.sum_congr rfl fun k _ ↦ hterm p hpN k]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← EuclideanSpace.norm_sq_eq]
  have hJψ_interior (N : ℕ) (p : ℕ) (hp1 : 1 ≤ p) (hp2 : p + 1 < N) (k : Fin q) :
      JacobiOperator.jacobiOperator a b (ψ N) ((k.1 : ℤ) + (p : ℤ) * (q : ℤ)) =
        floquetPhase ((p : ℝ) * θ) *
          (Matrix.toEuclideanLin (floquetMatrix q a b θ) v).ofLp k := by
    rw [JacobiOperator.jacobiOperator_apply]
    have hphase_mul (r : ℝ) :
        floquetPhase (((p : ℝ) + r) * θ) =
          floquetPhase ((p : ℝ) * θ) * floquetPhase (r * θ) := by
      simp only [floquetPhase_def, ← Complex.exp_add]; congr 1; push_cast; ring
    have ha_per : a ((k.1 : ℤ) + (p : ℤ) * (q : ℤ)) = a (k.1 : ℤ) := (hshift (k.1 : ℤ) p).1
    have hb_per : b ((k.1 : ℤ) + (p : ℤ) * (q : ℤ)) = b (k.1 : ℤ) := (hshift (k.1 : ℤ) p).2
    have hprev_val :
        (a ((k.1 : ℤ) + (p : ℤ) * (q : ℤ) - 1) : ℂ) *
            ψ N ((k.1 : ℤ) + (p : ℤ) * (q : ℤ) - 1) =
          floquetPhase ((p : ℝ) * θ) *
            ∑ j : Fin q,
              (if (j.1 + 1) % q = k.1 then
                (a (j.1 : ℤ) : ℂ) * (if j.1 + 1 = q then floquetPhase (-θ) else 1)
              else 0) * v.ofLp j := by
      let k_prev : Fin q := ⟨(k.1 + (q - 1)) % q, Nat.mod_lt _ hq⟩
      have hprev_iff (j : Fin q) : (j.1 + 1) % q = k.1 ↔ j = k_prev := by
        constructor
        · intro h; ext; simp only [k_prev]
          have hj : j.1 < q := j.2
          have h1 : (j.1 + 1 + (q - 1)) % q = (k.1 + (q - 1)) % q := by
            rw [Nat.add_mod (j.1 + 1), h, Nat.add_mod_mod]
          have hsum : j.1 + 1 + (q - 1) = j.1 + q := by omega
          rwa [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj] at h1
        · intro h; subst h; simp only [k_prev]
          have hk : k.1 < q := k.2
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hsum : k.1 + (q - 1) + 1 = k.1 + q := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      simp_rw [hprev_iff]
      rw [Finset.sum_eq_single k_prev _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · by_cases hq1 : k_prev.1 + 1 = q
        · have hk0 : k.1 = 0 := by
            have h := (hprev_iff k_prev).2 rfl
            rw [hq1, Nat.mod_self] at h; exact h.symm
          have hidx : (k.1 : ℤ) + (p : ℤ) * (q : ℤ) - 1 =
              (k_prev.1 : ℤ) + ((p - 1 : ℕ) : ℤ) * (q : ℤ) := by
            have hk_eq : (k_prev.1 : ℤ) + 1 = (q : ℤ) := by exact_mod_cast hq1
            have hp_eq : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
            simp only [hk0, CharP.cast_eq_zero, zero_add, hp_eq]; linarith
          rw [hidx, (hshift (k_prev.1 : ℤ) ((p - 1 : ℕ) : ℤ)).1,
            hψ_block N (p - 1) (by omega) k_prev]
          have hph : floquetPhase (((p - 1 : ℕ) : ℝ) * θ) =
              floquetPhase ((p : ℝ) * θ) * floquetPhase (-θ) := by
            have hp_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) + (-1) := by
              rw [Nat.cast_sub hp1, Nat.cast_one, sub_eq_add_neg]
            rw [hp_eq]
            simpa only [neg_one_mul] using hphase_mul (-1)
          simp only [↓reduceIte, hq1, hph]; ring
        · have hidx : (k.1 : ℤ) + (p : ℤ) * (q : ℤ) - 1 =
              (k_prev.1 : ℤ) + (p : ℤ) * (q : ℤ) := by
            have h := (hprev_iff k_prev).2 rfl
            have hklt : k_prev.1 + 1 < q := by omega
            rw [Nat.mod_eq_of_lt hklt] at h
            have hk_eq : (k_prev.1 : ℤ) + 1 = (k.1 : ℤ) := by exact_mod_cast h
            linarith
          rw [hidx, (hshift (k_prev.1 : ℤ) (p : ℤ)).1, hψ_block N p (by omega) k_prev]
          simp only [↓reduceIte, hq1, mul_one]; ring
      · intro j _ hj; simp [hj]
    have hnext_val :
        (a ((k.1 : ℤ) + (p : ℤ) * (q : ℤ)) : ℂ) *
            ψ N ((k.1 : ℤ) + (p : ℤ) * (q : ℤ) + 1) =
          floquetPhase ((p : ℝ) * θ) *
            ∑ j : Fin q,
              (if (k.1 + 1) % q = j.1 then
                (a (k.1 : ℤ) : ℂ) * (if k.1 + 1 = q then floquetPhase θ else 1)
              else 0) * v.ofLp j := by
      let k_next : Fin q := ⟨(k.1 + 1) % q, Nat.mod_lt _ hq⟩
      have hnext_iff (j : Fin q) : (k.1 + 1) % q = j.1 ↔ j = k_next :=
        ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by subst h; rfl⟩
      simp_rw [hnext_iff]
      rw [Finset.sum_eq_single k_next _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · by_cases hk1 : k.1 + 1 = q
        · have hidx : (k.1 : ℤ) + (p : ℤ) * (q : ℤ) + 1 =
              (k_next.1 : ℤ) + ((p + 1 : ℕ) : ℤ) * (q : ℤ) := by
            have hk0 : (k_next.1 : ℤ) = 0 := by simp [k_next, hk1]
            have hk_eq : (k.1 : ℤ) + 1 = (q : ℤ) := by exact_mod_cast hk1
            rw [hk0]; push_cast; linarith
          rw [hidx, ha_per, hψ_block N (p + 1) hp2 k_next]
          have hph : floquetPhase (((p + 1 : ℕ) : ℝ) * θ) =
              floquetPhase ((p : ℝ) * θ) * floquetPhase θ := by
            push_cast; simpa [one_mul] using hphase_mul 1
          simp only [↓reduceIte, hk1, hph]; ring
        · have hidx : (k.1 : ℤ) + (p : ℤ) * (q : ℤ) + 1 =
              (k_next.1 : ℤ) + (p : ℤ) * (q : ℤ) := by
            have hklt : k.1 + 1 < q := by omega
            have hk_eq : (k_next.1 : ℤ) = (k.1 : ℤ) + 1 := by
              simp only [k_next, Nat.mod_eq_of_lt hklt, Nat.cast_add, Nat.cast_one]
            rw [hk_eq]; ring
          rw [hidx, ha_per, hψ_block N p (by omega) k_next]
          simp only [↓reduceIte, hk1, mul_one]; ring
      · intro j _ hj; simp [hj]
    have hdiag_val :
        (b ((k.1 : ℤ) + (p : ℤ) * (q : ℤ)) : ℂ) *
            ψ N ((k.1 : ℤ) + (p : ℤ) * (q : ℤ)) =
          floquetPhase ((p : ℝ) * θ) *
            ∑ j : Fin q, (if k = j then (b (k.1 : ℤ) : ℂ) else 0) * v.ofLp j := by
      rw [Finset.sum_eq_single k _ (fun h ↦ absurd (Finset.mem_univ _) h), hb_per,
        hψ_block N p (by omega) k]
      · simp only [↓reduceIte]; ring
      · intro j _ hj; simp [Ne.symm hj]
    rw [hprev_val, hdiag_val, hnext_val]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, floquetMatrix_apply,
      add_mul, Finset.sum_add_distrib, mul_add]
    ring
  have hbound_M (M : ℕ) :
      ((M + 1 : ℕ) : ℝ) * ‖Matrix.toEuclideanLin (floquetMatrix q a b θ) v‖ ^ 2 ≤
        ((M + 3 : ℕ) : ℝ) * (‖JacobiOperator.jacobiOperator a b‖ * ‖v‖) ^ 2 := by
    let N := M + 3
    have hJψ_ge :
        ((M + 1 : ℕ) : ℝ) * ‖Matrix.toEuclideanLin (floquetMatrix q a b θ) v‖ ^ 2 ≤
          ‖JacobiOperator.jacobiOperator a b (ψ N)‖ ^ 2 := by
      have hnorm := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        (JacobiOperator.jacobiOperator a b (ψ N))
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
      rw [hnorm]
      let S : Finset ℤ := Finset.image
        (fun pk : ℕ × Fin q ↦ (pk.2.1 : ℤ) + ((pk.1 + 1 : ℕ) : ℤ) * (q : ℤ))
        (Finset.range (M + 1) ×ˢ Finset.univ)
      have hinj : Set.InjOn
          (fun pk : ℕ × Fin q ↦ (pk.2.1 : ℤ) + ((pk.1 + 1 : ℕ) : ℤ) * (q : ℤ))
          (Finset.range (M + 1) ×ˢ Finset.univ : Finset (ℕ × Fin q)) := by
        intro ⟨p₁, k₁⟩ _ ⟨p₂, k₂⟩ _ heq
        dsimp only at heq
        have hk₁ : (k₁.1 : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr k₁.2
        have hk₂ : (k₂.1 : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr k₂.2
        have hp_eq : p₁ = p₂ := by
          have := congrArg (· / (q : ℤ)) heq
          rw [Int.add_mul_ediv_right _ _ (ne_of_gt hqZ),
            Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) hk₁,
            Int.add_mul_ediv_right _ _ (ne_of_gt hqZ),
            Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) hk₂, zero_add, zero_add] at this
          have : (p₁ + 1 : ℕ) = (p₂ + 1 : ℕ) := by exact_mod_cast this
          omega
        subst hp_eq
        have hk_eq_z : (k₁.1 : ℤ) = (k₂.1 : ℤ) := by linarith
        have hk_eq : k₁ = k₂ := Fin.ext (by exact_mod_cast hk_eq_z)
        subst hk_eq; rfl
      have hfin_eq : ∑ m ∈ S, ‖JacobiOperator.jacobiOperator a b (ψ N) m‖ ^ 2 =
          ((M + 1 : ℕ) : ℝ) * ‖Matrix.toEuclideanLin (floquetMatrix q a b θ) v‖ ^ 2 := by
        rw [Finset.sum_image hinj, Finset.sum_product]
        have hterm : ∀ p ∈ Finset.range (M + 1), ∀ k : Fin q,
            ‖JacobiOperator.jacobiOperator a b (ψ N)
              ((k.1 : ℤ) + ((p + 1 : ℕ) : ℤ) * (q : ℤ))‖ ^ 2 =
              ‖(Matrix.toEuclideanLin (floquetMatrix q a b θ) v).ofLp k‖ ^ 2 := by
          intro p hpM k
          have hpN : (p + 1) + 1 < N := by have := Finset.mem_range.mp hpM; omega
          rw [hJψ_interior N (p + 1) (by omega) hpN k, norm_mul, norm_floquetPhase, one_mul]
        simp_rw [Finset.sum_congr rfl fun p hpM ↦ Finset.sum_congr rfl fun k _ ↦ hterm p hpM k]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← EuclideanSpace.norm_sq_eq]
      rw [← hfin_eq]
      have hsumm : Summable (fun m : ℤ ↦ ‖JacobiOperator.jacobiOperator a b (ψ N) m‖ ^ 2) := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lp.memℓp (JacobiOperator.jacobiOperator a b (ψ N))).summable
            (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      exact Summable.sum_le_tsum S (fun _ _ ↦ sq_nonneg _) hsumm
    calc ((M + 1 : ℕ) : ℝ) * ‖Matrix.toEuclideanLin (floquetMatrix q a b θ) v‖ ^ 2
        ≤ ‖JacobiOperator.jacobiOperator a b (ψ N)‖ ^ 2 := hJψ_ge
      _ ≤ (‖JacobiOperator.jacobiOperator a b‖ * ‖ψ N‖) ^ 2 := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ((M + 3 : ℕ) : ℝ) * (‖JacobiOperator.jacobiOperator a b‖ * ‖v‖) ^ 2 := by
          rw [mul_pow, hψ_norm_sq N]; simp [N]; ring
  have hsq : ‖Matrix.toEuclideanLin (floquetMatrix q a b θ) v‖ ^ 2 ≤
      (‖JacobiOperator.jacobiOperator a b‖ * ‖v‖) ^ 2 := by
    by_contra hlt
    push Not at hlt
    set δ := ‖Matrix.toEuclideanLin (floquetMatrix q a b θ) v‖ ^ 2 -
      (‖JacobiOperator.jacobiOperator a b‖ * ‖v‖) ^ 2
    have hδ : 0 < δ := sub_pos.mpr hlt
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * (‖JacobiOperator.jacobiOperator a b‖ * ‖v‖) ^ 2 / δ)
    have hM' : 2 * (‖JacobiOperator.jacobiOperator a b‖ * ‖v‖) ^ 2 < (M : ℝ) * δ :=
      (div_lt_iff₀ hδ).mp hM
    have hb := hbound_M M
    push_cast at hb
    nlinarith [show δ = ‖Matrix.toEuclideanLin (floquetMatrix q a b θ) v‖ ^ 2 -
      (‖JacobiOperator.jacobiOperator a b‖ * ‖v‖) ^ 2 from rfl]
  change ‖Matrix.toEuclideanLin (floquetMatrix q a b θ) v‖ ≤
    ‖JacobiOperator.jacobiOperator a b‖ * ‖v‖
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (floquetMatrix q a b θ) v),
    mul_nonneg (norm_nonneg (JacobiOperator.jacobiOperator a b)) (norm_nonneg v)]

/-- Weyl perturbation bound for $q$-periodic Jacobi matrices
(Proposition 3.1, lines 500–509):
$|\lambda_{q,k}^{(1)}(\theta) - \lambda_{q,k}^{(2)}(\theta)| \le
\|\mathfrak{J}_{a_1,b_1} - \mathfrak{J}_{a_2,b_2}\|$. -/
theorem abs_floquetEigenvalue_sub_le_jacobi_norm {q : ℕ} (hq : 0 < q)
    {a₁ b₁ a₂ b₂ : LInftyReal} (hp₁ : isPeriodic q a₁ b₁) (hp₂ : isPeriodic q a₂ b₂)
    (θ : ℝ) (k : Fin q) :
    |floquetEigenvalue q a₁ b₁ θ k - floquetEigenvalue q a₂ b₂ θ k| ≤
      ‖JacobiOperator.jacobiOperator a₁ b₁ - JacobiOperator.jacobiOperator a₂ b₂‖ := by
  have hp_sub : isPeriodic q (a₁ - a₂) (b₁ - b₂) := by
    refine ⟨hq, fun n ↦ ?_⟩
    simp only [lp.coeFn_sub, Pi.sub_apply, (hp₁.2 n).1, (hp₂.2 n).1, (hp₁.2 n).2,
      (hp₂.2 n).2, and_self]
  have hlin : JacobiOperator.jacobiOperator a₁ b₁ - JacobiOperator.jacobiOperator a₂ b₂ =
      JacobiOperator.jacobiOperator (a₁ - a₂) (b₁ - b₂) := by
    ext ψ m; simp [JacobiOperator.jacobiOperator_apply]; ring
  calc |floquetEigenvalue q a₁ b₁ θ k - floquetEigenvalue q a₂ b₂ θ k|
      ≤ ‖floquetMatrix q a₁ b₁ θ - floquetMatrix q a₂ b₂ θ‖ :=
        abs_floquetEigenvalue_sub_le q a₁ b₁ a₂ b₂ θ k
    _ = ‖floquetMatrix q (a₁ - a₂) (b₁ - b₂) θ‖ := by rw [floquetMatrix_sub]
    _ ≤ ‖JacobiOperator.jacobiOperator (a₁ - a₂) (b₁ - b₂)‖ :=
        norm_floquetMatrix_le_norm_jacobiOperator hq hp_sub θ
    _ = ‖JacobiOperator.jacobiOperator a₁ b₁ - JacobiOperator.jacobiOperator a₂ b₂‖ := by
        rw [← hlin]

/-- For $(a, b) \in \mathcal{J}(R)$, every Floquet eigenvalue satisfies
$|\lambda_{q,k}(\theta)| \le 3 R$. -/
lemma abs_floquetEigenvalue_le_three_mul {q : ℕ} {R : ℝ} {a b : LInftyReal}
    (hR : isRBounded R a b) (θ : ℝ) (k : Fin q) :
    |floquetEigenvalue q a b θ k| ≤ 3 * R := by
  have h0 : floquetEigenvalue q 0 0 θ k = 0 := by
    have hm : floquetMatrix q 0 0 θ = 0 := by ext i j; simp
    simp only [floquetEigenvalue, Matrix.IsHermitian.eigenvaluesInc_def,
      Matrix.IsHermitian.eigenvalues₀]
    let r := (Fin.cast (Fintype.card_fin q).symm k).rev
    have hT0 := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_floquetMatrix q 0 0 θ)
    have heig := hT0.apply_eigenvectorBasis finrank_euclideanSpace r
    have hzero_app : (Matrix.toEuclideanLin (floquetMatrix q 0 0 θ))
        (hT0.eigenvectorBasis finrank_euclideanSpace r) = 0 := by
      ext i; simp [hm]
    rw [hzero_app] at heig
    have hne : hT0.eigenvectorBasis finrank_euclideanSpace r ≠ 0 :=
      (hT0.eigenvectorBasis finrank_euclideanSpace).orthonormal.ne_zero r
    rcases smul_eq_zero.mp heig.symm with hval | hvec
    · exact Complex.ofReal_eq_zero.mp hval
    · exact absurd hvec hne
  calc |floquetEigenvalue q a b θ k|
      = |floquetEigenvalue q a b θ k - floquetEigenvalue q 0 0 θ k| := by rw [h0, sub_zero]
    _ ≤ ‖floquetMatrix q a b θ - floquetMatrix q 0 0 θ‖ :=
        abs_floquetEigenvalue_sub_le q a b 0 0 θ k
    _ ≤ 3 * R := by
        have hm : floquetMatrix q 0 0 θ = 0 := by ext i j; simp
        rw [hm, sub_zero]
        exact norm_floquetMatrix_le_three_mul hR θ

/-- Periodicity $\lambda_{q,k}(\theta + 1) = \lambda_{q,k}(\theta)$. -/
lemma floquetEigenvalue_periodic (q : ℕ) (a b : LInftyReal) (θ : ℝ) (k : Fin q) :
    floquetEigenvalue q a b (θ + 1) k = floquetEigenvalue q a b θ k := by
  simp only [floquetEigenvalue]
  exact congrFun (Matrix.IsHermitian.eigenvaluesInc_congr (periodic_floquetMatrix q a b θ)
    (isHermitian_floquetMatrix q a b (θ + 1)) (isHermitian_floquetMatrix q a b θ)) _

/-- Reflection symmetry $\lambda_{q,k}(1 - \theta) = \lambda_{q,k}(\theta)$ (since
$\mathfrak{J}_q(1 - \theta) = \overline{\mathfrak{J}_q(\theta)}$). -/
lemma floquetEigenvalue_one_sub (q : ℕ) (a b : LInftyReal) (θ : ℝ) (k : Fin q) :
    floquetEigenvalue q a b (1 - θ) k = floquetEigenvalue q a b θ k := by
  have hp1 : floquetPhase (1 - θ) = (starRingEnd ℂ) (floquetPhase θ) := by
    rw [RCLike.star_def.symm, star_floquetPhase]
    have : 1 - θ = -θ + 1 := by ring
    rw [this]
    simp only [floquetPhase_def]
    have : 2 * Real.pi * ((-θ + 1 : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * ((-θ : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hp2 : floquetPhase (-(1 - θ)) = (starRingEnd ℂ) (floquetPhase (-θ)) := by
    rw [RCLike.star_def.symm, ← star_floquetPhase, RCLike.star_def, hp1,
      RingHomCompTriple.comp_apply, RingHom.id_apply, ← RCLike.star_def, star_floquetPhase,
      neg_neg]
  have hconj : floquetMatrix q a b (1 - θ) = (floquetMatrix q a b θ).map (starRingEnd ℂ) := by
    ext i j
    simp only [floquetMatrix_apply, Matrix.map_apply, map_add, hp1, hp2]
    split_ifs <;> simp
  have hH1 := isHermitian_floquetMatrix q a b (1 - θ)
  have hH2 := isHermitian_floquetMatrix q a b θ
  have hT1 := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH1
  have hT2 := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH2
  let b2 := hT2.eigenvectorBasis finrank_euclideanSpace
  let v : Fin (Fintype.card (Fin q)) → EuclideanSpace ℂ (Fin q) := fun r ↦
    WithLp.toLp 2 (fun i : Fin q ↦ star (b2 r i))
  have hv_ortho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro r₁ r₂
    have horth := (orthonormal_iff_ite.mp b2.orthonormal) r₂ r₁
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, v] at horth ⊢
    convert horth using 2
    · simp [mul_comm]
    · simp [eq_comm]
  let w : OrthonormalBasis (Fin (Fintype.card (Fin q))) ℂ (EuclideanSpace ℂ (Fin q)) :=
    (basisOfLinearIndependentOfCardEqFinrank' v hv_ortho.linearIndependent
      (by simp [finrank_euclideanSpace])).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank'] using hv_ortho)
  have hw_eig : ∀ r : Fin (Fintype.card (Fin q)),
      Matrix.toEuclideanLin (floquetMatrix q a b (1 - θ)) (w r) =
        (hH2.eigenvalues₀ r : ℂ) • w r := by
    intro r
    have hw_r : w r = v r := by
      simp [w, coe_basisOfLinearIndependentOfCardEqFinrank']
    rw [hw_r]
    have heig2 := congrArg WithLp.ofLp (hT2.apply_eigenvectorBasis finrank_euclideanSpace r)
    ext i
    have hi := congrArg (starRingEnd ℂ) (congrFun heig2 i)
    dsimp only [b2, Matrix.IsHermitian.eigenvalues₀] at hi ⊢
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      PiLp.smul_apply, smul_eq_mul, hconj, v, RCLike.star_def, map_sum, map_mul,
      RCLike.conj_ofReal] at hi ⊢
    exact hi
  have heq := hT1.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace w
    (fun _ _ hrs ↦ hH2.eigenvalues₀_antitone hrs) hw_eig
  simp only [floquetEigenvalue, Matrix.IsHermitian.eigenvaluesInc_def,
    Matrix.IsHermitian.eigenvalues₀]
  exact congrFun heq _

/-! ### Floquet Discriminant and Polynomial Representation -/

/-- The Floquet discriminant $\Delta_q(z) = \mathrm{tr}(M^{(q)}(z; a, b))$. -/
@[nolint defsWithUnderscore]
def floquetDiscriminant (q : ℕ) (a b : LInftyReal) (z : ℂ) : ℂ :=
  Matrix.trace (JacobiOperator.transferProd a b z q)

lemma floquetDiscriminant_def (q : ℕ) (a b : LInftyReal) (z : ℂ) :
    floquetDiscriminant q a b z = Matrix.trace (JacobiOperator.transferProd a b z q) := by rfl

/-- Real polynomial representation of the first-kind Dirichlet determinant $P_N(X; a, b)$. -/
@[nolint defsWithUnderscore]
def dirichletPolyPReal (a b : LInftyReal) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X - Polynomial.C (b 0)
  | N + 2 => (Polynomial.X - Polynomial.C (b (N + 1 : ℕ))) * dirichletPolyPReal a b (N + 1) -
      Polynomial.C ((a N) ^ 2) * dirichletPolyPReal a b N

@[simp]
lemma dirichletPolyPReal_zero (a b : LInftyReal) : dirichletPolyPReal a b 0 = 1 := by rfl

@[simp]
lemma dirichletPolyPReal_one (a b : LInftyReal) :
    dirichletPolyPReal a b 1 = Polynomial.X - Polynomial.C (b 0) := by rfl

@[simp]
lemma dirichletPolyPReal_add_two (a b : LInftyReal) (N : ℕ) :
    dirichletPolyPReal a b (N + 2) =
      (Polynomial.X - Polynomial.C (b (N + 1 : ℕ))) * dirichletPolyPReal a b (N + 1) -
        Polynomial.C ((a N) ^ 2) * dirichletPolyPReal a b N := by rfl

/-- Real polynomial representation of the second-kind Dirichlet determinant $Q_N(X; a, b)$. -/
@[nolint defsWithUnderscore]
def dirichletPolyQReal (a b : LInftyReal) : ℕ → Polynomial ℝ
  | 0 => 0
  | 1 => 1
  | N + 2 => (Polynomial.X - Polynomial.C (b (N + 1 : ℕ))) * dirichletPolyQReal a b (N + 1) -
      Polynomial.C ((a N) ^ 2) * dirichletPolyQReal a b N

@[simp]
lemma dirichletPolyQReal_zero (a b : LInftyReal) : dirichletPolyQReal a b 0 = 0 := by rfl

@[simp]
lemma dirichletPolyQReal_one (a b : LInftyReal) : dirichletPolyQReal a b 1 = 1 := by rfl

@[simp]
lemma dirichletPolyQReal_add_two (a b : LInftyReal) (N : ℕ) :
    dirichletPolyQReal a b (N + 2) =
      (Polynomial.X - Polynomial.C (b (N + 1 : ℕ))) * dirichletPolyQReal a b (N + 1) -
        Polynomial.C ((a N) ^ 2) * dirichletPolyQReal a b N := by rfl

/-- Real polynomial representation of the Floquet discriminant $\Delta_q(X)$ ($q \ge 1$). -/
@[nolint defsWithUnderscore]
def floquetDiscriminantPoly (q : ℕ) (a b : LInftyReal) : Polynomial ℝ :=
  Polynomial.C ((∏ j ∈ Finset.range q, a j)⁻¹) *
    (dirichletPolyPReal a b q -
      Polynomial.C ((a ((q - 1 : ℕ) : ℤ)) ^ 2) * dirichletPolyQReal a b (q - 1))

lemma floquetDiscriminantPoly_def (q : ℕ) (a b : LInftyReal) :
    floquetDiscriminantPoly q a b =
      Polynomial.C ((∏ j ∈ Finset.range q, a j)⁻¹) *
        (dirichletPolyPReal a b q -
          Polynomial.C ((a ((q - 1 : ℕ) : ℤ)) ^ 2) * dirichletPolyQReal a b (q - 1)) := by rfl

private lemma det_sub_dirichletMatrix_rec (a b : ℤ → ℝ) (z : ℂ) (m N : ℕ) :
    (z • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ) -
        JacobiOperator.dirichletMatrix a b m (N + 2)).det =
      (z - (b ((m : ℤ) + (N + 1 : ℕ)) : ℂ)) *
        (z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) -
          JacobiOperator.dirichletMatrix a b m (N + 1)).det -
      (a ((m : ℤ) + (N : ℕ)) : ℂ) ^ 2 *
        (z • (1 : Matrix (Fin N) (Fin N) ℂ) -
          JacobiOperator.dirichletMatrix a b m N).det := by
  let M : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ :=
    z • 1 - JacobiOperator.dirichletMatrix a b m (N + 2)
  have hsucc_last : (Fin.last N).castSucc.succAbove (Fin.last N) = Fin.last (N + 1) := by
    ext; simp [Fin.succAbove]
  have hsub_last : M.submatrix Fin.castSucc Fin.castSucc =
      z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) -
        JacobiOperator.dirichletMatrix a b m (N + 1) := by
    ext i j; simp [M, JacobiOperator.dirichletMatrix_apply, Matrix.one_apply, Fin.ext_iff]
  let B := M.submatrix Fin.castSucc ((Fin.last N).castSucc.succAbove)
  have hB_det : B.det = -(a ((m : ℤ) + (N : ℕ)) : ℂ) *
        (z • (1 : Matrix (Fin N) (Fin N) ℂ) - JacobiOperator.dirichletMatrix a b m N).det := by
    have hlast : B (Fin.last N) (Fin.last N) = -(a ((m : ℤ) + (N : ℕ)) : ℂ) := by
      simp [B, M, hsucc_last, JacobiOperator.dirichletMatrix_apply, Fin.ext_iff]
    have hzero : ∀ i : Fin N, B i.castSucc (Fin.last N) = 0 := fun i ↦ by
      have hi : (i : ℕ) < N := i.isLt
      simp only [B, M, Matrix.submatrix_apply, hsucc_last, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, JacobiOperator.dirichletMatrix_apply, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_last]
      split_ifs <;> try omega
      simp
    have hminor : B.submatrix Fin.castSucc Fin.castSucc =
        z • (1 : Matrix (Fin N) (Fin N) ℂ) - JacobiOperator.dirichletMatrix a b m N := by
      ext i j
      have hsucc_j : (Fin.last N).castSucc.succAbove j.castSucc = j.castSucc.castSucc := by
        ext; simp [Fin.succAbove]
      simp [B, M, hsucc_j, JacobiOperator.dirichletMatrix_apply, Matrix.one_apply, Fin.ext_iff]
    rw [Matrix.det_succ_column B (Fin.last N), Fin.sum_univ_castSucc]
    simp only [hzero, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
      Fin.succAbove_last, hminor, hlast, Fin.val_last]
    rw [Even.neg_one_pow ⟨N, rfl⟩, one_mul]
  change M.det = _
  rw [Matrix.det_succ_row M (Fin.last (N + 1)), Fin.sum_univ_castSucc,
    Finset.sum_eq_single (Fin.last N)]
  · have hM_last_last : M (Fin.last (N + 1)) (Fin.last (N + 1)) =
        z - (b ((m : ℤ) + (N + 1 : ℕ)) : ℂ) := by
      simp [M, JacobiOperator.dirichletMatrix_apply]
    have hM_last_prev : M (Fin.last (N + 1)) (Fin.last N).castSucc =
        -(a ((m : ℤ) + (N : ℕ)) : ℂ) := by
      simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        JacobiOperator.dirichletMatrix_apply, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> try omega
      simp
    simp only [Fin.succAbove_last, hsub_last, hM_last_last, hM_last_prev]
    change (-1 : ℂ) ^ ((Fin.last (N + 1) : ℕ) + ((Fin.last N).castSucc : ℕ)) *
        -(a ((m : ℤ) + (N : ℕ)) : ℂ) * B.det +
      (-1 : ℂ) ^ ((Fin.last (N + 1) : ℕ) + (Fin.last (N + 1) : ℕ)) *
        (z - (b ((m : ℤ) + (N + 1 : ℕ)) : ℂ)) *
        (z • 1 - JacobiOperator.dirichletMatrix a b m (N + 1)).det = _
    simp only [hB_det, Fin.val_last, Fin.val_castSucc]
    rw [Odd.neg_one_pow ⟨N, by ring⟩, Even.neg_one_pow ⟨N + 1, rfl⟩]; ring
  · intro j _ hj
    have hjlt : (j : ℕ) < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (Fin.val_ne_of_ne hj)
    have hM0 : M (Fin.last (N + 1)) j.castSucc = 0 := by
      simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        JacobiOperator.dirichletMatrix_apply, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> try omega
      simp
    simp [hM0]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

private lemma dirichletPolyPReal_eval (a b : LInftyReal) (z : ℂ) (N : ℕ) :
    (dirichletPolyPReal a b N).eval₂ (algebraMap ℝ ℂ) z =
      JacobiOperator.dirichletPolyP a b z N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases N with _ | _ | k
    · simp [dirichletPolyPReal]
    · simp [dirichletPolyPReal]
    · simp only [dirichletPolyPReal, eval₂_sub, eval₂_mul, eval₂_X, eval₂_C,
        Complex.coe_algebraMap]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      simp_rw [JacobiOperator.dirichletPolyP_def]
      have hrec := det_sub_dirichletMatrix_rec a b z 0 k
      simpa [Nat.cast_zero, zero_add] using hrec.symm

private lemma dirichletPolyQReal_eval (a b : LInftyReal) (z : ℂ) (N : ℕ) :
    (dirichletPolyQReal a b N).eval₂ (algebraMap ℝ ℂ) z =
      JacobiOperator.dirichletPolyQ a b z N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases N with _ | _ | k
    · simp [dirichletPolyQReal]
    · simp [dirichletPolyQReal]
    · simp only [dirichletPolyQReal, eval₂_sub, eval₂_mul, eval₂_X, eval₂_C,
        Complex.coe_algebraMap]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      cases k with
      | zero => simp [JacobiOperator.dirichletPolyQ_succ]
      | succ m =>
        simp_rw [JacobiOperator.dirichletPolyQ_succ]
        have hrec := det_sub_dirichletMatrix_rec a b z 1 m
        have hb_idx : ((1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) := by
          push_cast; ring
        have ha_idx : ((1 : ℕ) : ℤ) + (m : ℤ) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hb_idx, ha_idx] at hrec
        push_cast at hrec ⊢
        exact hrec.symm

/-- Trace identity $\Delta_q(z) = \frac{P_q(z) - a_{q-1}^2 Q_{q-1}(z)}{\prod_{j=0}^{q-1} a_j}$
for $q \ge 1$. -/
theorem floquetDiscriminant_eq_dirichlet {q : ℕ} (hq : 0 < q) (a b : LInftyReal)
    (ha : ∀ n : ℤ, a n ≠ 0) (z : ℂ) :
    floquetDiscriminant q a b z =
      (JacobiOperator.dirichletPolyP a b z q -
        (a ((q - 1 : ℕ) : ℤ) : ℂ) ^ 2 * JacobiOperator.dirichletPolyQ a b z (q - 1)) /
        (∏ j ∈ Finset.range q, (a j : ℂ)) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  simp only [floquetDiscriminant, JacobiOperator.transferProd_succ_eq_dirichlet b ha z N,
    Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Nat.succ_sub_one]
  have hπN : (∏ k ∈ Finset.range N, (a k : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Complex.ofReal_ne_zero.mpr (ha k)
  have hπN1 : ∏ k ∈ Finset.range (N + 1), (a k : ℂ) =
      (∏ k ∈ Finset.range N, (a k : ℂ)) * (a (N : ℤ) : ℂ) := Finset.prod_range_succ _ N
  have haN : (a (N : ℤ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha (N : ℤ))
  rw [hπN1]; field_simp [hπN, haN]; ring

/-- Evaluation of `floquetDiscriminantPoly` equals `floquetDiscriminant` on $\mathbb{R}$. -/
lemma floquetDiscriminantPoly_eval {q : ℕ} (hq : 0 < q) (a b : LInftyReal)
    (ha : ∀ n : ℤ, a n ≠ 0) (x : ℝ) :
    (floquetDiscriminantPoly q a b).eval x = (floquetDiscriminant q a b x).re := by
  have h1 : (((floquetDiscriminantPoly q a b).eval x : ℝ) : ℂ) =
      (floquetDiscriminantPoly q a b).eval₂ (algebraMap ℝ ℂ) (x : ℂ) := by
    simp [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
  have h2 : (floquetDiscriminantPoly q a b).eval₂ (algebraMap ℝ ℂ) (x : ℂ) =
      floquetDiscriminant q a b x := by
    simp only [floquetDiscriminantPoly, eval₂_mul, eval₂_sub, eval₂_C, Complex.coe_algebraMap,
      dirichletPolyPReal_eval, dirichletPolyQReal_eval,
      floquetDiscriminant_eq_dirichlet hq a b ha]
    push_cast; rw [div_eq_inv_mul]
  rw [← Complex.ofReal_re ((floquetDiscriminantPoly q a b).eval x), h1, h2]

end Papers.arxiv_2509_16787

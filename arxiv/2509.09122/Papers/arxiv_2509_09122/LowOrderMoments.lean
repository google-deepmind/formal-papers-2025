module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntao Lu, Yunxin Zhang, "Approximation
   Error of the Burst Approximation for a Stochastic Gene Expression Model", arXiv:2509.09122
   (v3), https://arxiv.org/abs/2509.09122. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import PaperLib.Probability.MarkovProcess.DeviationMatrix
public import Papers.arxiv_2509_09122.HierarchicalSolver

/-!
# Stationary Gene-State Distribution and Explicit Low-Order Binomial Moments

Formalization of Section 3.3 (`\label{sec6}`, Eq. `\eqref{LowBMcoarse}`) and Appendix C
(Eqs. `\eqref{LowBM}`, `\eqref{trick}`) of Yuntao Lu and Yunxin Zhang, *Approximation Error of
the Burst Approximation for a Stochastic Gene Expression Model* (`arXiv:2509.09122v3`), proved
under standard Lean axioms:

1. **Stationary gene-state distribution (`IsStationaryDist`,
   `isStationaryDist_iff_isCTMCGlobalBalance`, `ctmcStationary_isStationaryDist`,
   `exists_unique_isStationaryDist_of_isIrreducibleGenerator`)**: global balance characterization
   and existence/uniqueness of `π` satisfying `πᵀ D = 0` and `πᵀ 1 = 1` for irreducible `R.D`.
2. **Coarse-grained moments and PMF (`coarseBinomialMomentOf`, `coarseBinomialMoment`,
   `coarsePMF`)**: projections `B_{p,q} = πᵀ 𝓑_{p,q} 1` and `P(m, n) = πᵀ ℙ(m, n) 1`.
3. **Explicit low-order moments (`hierarchicalSolver_one_zero` through
   `hierarchicalSolver_zero_two`, `inv_smul_one_sub_generator_mulVec_ones`,
   `coarseBinomialMoment_one_zero` through `coarseBinomialMoment_zero_two`)**: closed-form
   matrix and coarse-grained binomial moments for `p + q ≤ 2` and the resolvent column-sum
   identity `(k I - D)⁻¹ 1 = k⁻¹ 1`.

## Main declarations

* `Papers.arxiv_2509_09122.IsStationaryDist`,
  `Papers.arxiv_2509_09122.exists_unique_isStationaryDist_of_isIrreducibleGenerator`,
  `Papers.arxiv_2509_09122.coarseBinomialMoment`, `Papers.arxiv_2509_09122.coarsePMF`
* `Papers.arxiv_2509_09122.hierarchicalSolver_one_zero`,
  `Papers.arxiv_2509_09122.hierarchicalSolver_zero_one`,
  `Papers.arxiv_2509_09122.hierarchicalSolver_two_zero`,
  `Papers.arxiv_2509_09122.hierarchicalSolver_one_one`,
  `Papers.arxiv_2509_09122.hierarchicalSolver_zero_two`,
  `Papers.arxiv_2509_09122.inv_smul_one_sub_generator_mulVec_ones`,
  `Papers.arxiv_2509_09122.coarseBinomialMoment_zero_two`
-/

@[expose] public section

open Finset
open scoped BigOperators Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2509_09122

variable {S : Type*}

/-! ### Section 3.3: Stationary distribution and coarse-grained binomial moments -/

section MomentHierarchy

variable [Fintype S] [DecidableEq S]

/-- A probability weight vector `π : S → ℝ` is a stationary distribution of the gene-state
Markov chain with generator `R.D` when `π ≥ 0`, `∑ i, π i = 1`, and `π ᵥ* R.D = 0`. -/
def IsStationaryDist (R : GeneExpressionRates S) (π : S → ℝ) : Prop :=
  ProbabilityTheory.IsProbWeight π ∧ π ᵥ* R.D = 0

/-- Unfolding lemma for `IsStationaryDist`. -/
theorem isStationaryDist_def (R : GeneExpressionRates S) (π : S → ℝ) :
    IsStationaryDist R π = (ProbabilityTheory.IsProbWeight π ∧ π ᵥ* R.D = 0) := rfl

/-- Characterization of `IsStationaryDist`. -/
@[simp]
theorem isStationaryDist_iff (R : GeneExpressionRates S) (π : S → ℝ) :
    IsStationaryDist R π ↔ ProbabilityTheory.IsProbWeight π ∧ π ᵥ* R.D = 0 := Iff.rfl

/-- Equivalence between `IsStationaryDist R π` and canonical CTMC global balance
`ProbabilityTheory.IsCTMCGlobalBalance R.D π`. -/
theorem isStationaryDist_iff_isCTMCGlobalBalance (R : GeneExpressionRates S) (π : S → ℝ) :
    IsStationaryDist R π ↔ ProbabilityTheory.IsCTMCGlobalBalance R.D π := by
  change ProbabilityTheory.IsProbWeight π ∧ π ᵥ* R.D = 0 ↔
    ProbabilityTheory.IsCTMCGlobalBalance (fun i j ↦ R.D i j) π
  rw [ProbabilityTheory.isCTMCGlobalBalance_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  have hsplit : (π ᵥ* R.D) j = π j * R.D j j + ∑ i ∈ Finset.univ.erase j, π i * R.D i j := by
    simp only [Matrix.vecMul, dotProduct]
    exact (Finset.add_sum_erase Finset.univ (fun i ↦ π i * R.D i j) (Finset.mem_univ j)).symm
  have hdiag : R.D j j = -ProbabilityTheory.outgoingRate R.D j := by
    rw [← Matrix.departureRate_eq_outgoingRate R.D j,
      Matrix.departureRate_eq_neg_diag_of_row_sum (R.D_row_sum j), neg_neg]
  simp only [Pi.zero_apply, hsplit, hdiag]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For an irreducible generator `R.D` on a nonempty state space, `hIrr.ctmcStationary` is a
stationary distribution `IsStationaryDist R hIrr.ctmcStationary`. -/
theorem ctmcStationary_isStationaryDist [Nonempty S] (R : GeneExpressionRates S)
    (hIrr : R.D.IsIrreducibleGenerator) :
    IsStationaryDist R hIrr.ctmcStationary :=
  ⟨⟨hIrr.isProbDist_ctmcStationary.nonneg, hIrr.isProbDist_ctmcStationary.sum_eq_one⟩,
    hIrr.ctmcStationary_vecMul⟩

/-- Every gene state has strictly positive stationary probability under an irreducible generator
`R.D`. -/
theorem ctmcStationary_pos [Nonempty S] (R : GeneExpressionRates S)
    (hIrr : R.D.IsIrreducibleGenerator) (i : S) :
    0 < hIrr.ctmcStationary i :=
  hIrr.ctmcStationary_pos i

/-- **Existence and Uniqueness of Stationary Gene-State Distribution (`main.tex`, Section 3.3)**:
if `R.D` is irreducible on a nonempty finite state space `S`, there exists a unique vector
`π : S → ℝ` satisfying `π ≥ 0`, `∑ i, π i = 1`, and `π ᵥ* R.D = 0`. -/
theorem exists_unique_isStationaryDist_of_isIrreducibleGenerator [Nonempty S]
    (R : GeneExpressionRates S) (hIrr : R.D.IsIrreducibleGenerator) :
    ∃! π : S → ℝ, IsStationaryDist R π :=
  ⟨hIrr.ctmcStationary, ctmcStationary_isStationaryDist R hIrr, fun _ hπ ↦
    hIrr.eq_ctmcStationary (ProbabilityTheory.isProbDist_iff.mpr ⟨hπ.1.1, hπ.1.2⟩) hπ.2⟩

/-- **Uniqueness of Normalized Stationary Vector without A Priori Nonnegativity (`main.tex`,
Section 3.3, line 214)**: if `R.D` is irreducible on a nonempty finite state space `S`, any vector
`π : S → ℝ` satisfying `π ᵥ* R.D = 0` and `∑ i, π i = 1` equals `hIrr.ctmcStationary`. -/
theorem eq_ctmcStationary_of_vecMul_eq_zero_sum_eq_one [Nonempty S] (R : GeneExpressionRates S)
    (hIrr : R.D.IsIrreducibleGenerator) {π : S → ℝ} (hstat : π ᵥ* R.D = 0)
    (hsum : ∑ i : S, π i = 1) :
    π = hIrr.ctmcStationary := by
  have hmul : π ᵥ* ((-R.D) * hIrr.ctmcDeviationMatrix) =
      π ᵥ* (1 - hIrr.ctmcStationaryMatrix) :=
    congr_arg (π ᵥ* ·) hIrr.neg_mul_ctmcDeviationMatrix
  have hlhs : π ᵥ* ((-R.D) * hIrr.ctmcDeviationMatrix) = 0 := by
    rw [← Matrix.vecMul_vecMul, Matrix.vecMul_neg, hstat, neg_zero, Matrix.zero_vecMul]
  have hproj : π ᵥ* hIrr.ctmcStationaryMatrix = hIrr.ctmcStationary := by
    ext j
    simp [Matrix.vecMul, dotProduct, ← Finset.sum_mul, hsum]
  rw [hlhs, Matrix.vecMul_sub, Matrix.vecMul_one, hproj] at hmul
  exact sub_eq_zero.mp hmul.symm

/-- **Existence and Uniqueness of Normalized Left Null-Vector (`main.tex`, Section 3.3, line
214)**: if `R.D` is irreducible on a nonempty finite state space `S`, there exists a unique vector
`π : S → ℝ` satisfying `π ᵥ* R.D = 0` and `∑ i, π i = 1` (without a priori nonnegativity). -/
theorem exists_unique_vecMul_generator_sum_eq_one [Nonempty S] (R : GeneExpressionRates S)
    (hIrr : R.D.IsIrreducibleGenerator) :
    ∃! π : S → ℝ, π ᵥ* R.D = 0 ∧ ∑ i : S, π i = 1 :=
  ⟨hIrr.ctmcStationary, ⟨hIrr.ctmcStationary_vecMul, hIrr.isProbDist_ctmcStationary.sum_eq_one⟩,
    fun _ hπ ↦ eq_ctmcStationary_of_vecMul_eq_zero_sum_eq_one R hIrr hπ.1 hπ.2⟩

/-- Entrywise identification of `stationaryProjMatrix hIrr.ctmcStationary` with the canonical
CTMC stationary projection matrix `hIrr.ctmcStationaryMatrix`. -/
theorem stationaryProjMatrix_ctmcStationary_eq [Nonempty S] (R : GeneExpressionRates S)
    (hIrr : R.D.IsIrreducibleGenerator) :
    stationaryProjMatrix hIrr.ctmcStationary = hIrr.ctmcStationaryMatrix := by
  ext i j
  simp

/-- **Steady-State Semigroup Limit (`main.tex`, line 126)**: for an irreducible generator `R.D`,
`NormedSpace.exp (t • R.D)` converges as `t → ∞` to `stationaryProjMatrix hIrr.ctmcStationary`. -/
theorem tendsto_exp_smul_D_stationaryProjMatrix [Nonempty S] (R : GeneExpressionRates S)
    (hIrr : R.D.IsIrreducibleGenerator) :
    Filter.Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • R.D)) Filter.atTop
      (nhds (stationaryProjMatrix hIrr.ctmcStationary)) := by
  rw [stationaryProjMatrix_ctmcStationary_eq R hIrr]
  exact hIrr.tendsto_exp_smul_ctmcStationaryMatrix

/-- The `ℓ₁` norm of any stationary distribution equals `1`. -/
theorem IsStationaryDist.sum_abs_eq_one {R : GeneExpressionRates S} {π : S → ℝ}
    (hπ : IsStationaryDist R π) : ∑ i : S, |π i| = 1 := by
  rw [Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hπ.1.1 i), hπ.1.2]

/-- Hölder `(ℓ₁, ℓ_∞)` bound `|π ⬝ᵥ y| ≤ ‖y‖` for any stationary distribution `π`. -/
theorem IsStationaryDist.abs_dotProduct_le_norm {R : GeneExpressionRates S} {π : S → ℝ}
    (hπ : IsStationaryDist R π) (y : S → ℝ) : |π ⬝ᵥ y| ≤ ‖y‖ := by
  simp only [dotProduct]
  calc |∑ i : S, π i * y i| ≤ ∑ i : S, |π i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : S, π i * |y i| := Finset.sum_congr rfl fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (hπ.1.1 i)]
    _ ≤ ∑ i : S, π i * ‖y‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Real.norm_eq_abs (y i) ▸ norm_le_pi_norm y i) (hπ.1.1 i)
    _ = ‖y‖ := by rw [← Finset.sum_mul, hπ.1.2, one_mul]

/-- Coarse-grained `(p, q)`-th binomial moment `B_{p,q} = πᵀ B_{p,q} 1` for an arbitrary family
`B : ℕ → ℕ → Matrix S S ℝ`. -/
noncomputable def coarseBinomialMomentOf (B : ℕ → ℕ → Matrix S S ℝ) (π : S → ℝ)
    (p q : ℕ) : ℝ :=
  π ⬝ᵥ (B p q *ᵥ fun _ ↦ (1 : ℝ))

/-- Steady-state coarse-grained `(p, q)`-th binomial moment `B_{p,q} = πᵀ 𝓑_{p,q} 1`. -/
noncomputable def coarseBinomialMoment (R : GeneExpressionRates S) (π : S → ℝ) (p q : ℕ) : ℝ :=
  coarseBinomialMomentOf (hierarchicalSolver R) π p q

/-- Coarse-grained probability mass function `P(m, n) = πᵀ ℙ(m, n) 1`. -/
def coarsePMF (P : ℕ → ℕ → Matrix S S ℝ) (π : S → ℝ) (m n : ℕ) : ℝ :=
  π ⬝ᵥ (P m n *ᵥ fun _ ↦ (1 : ℝ))

/-! ### Appendix C: Explicit low-order matrix and coarse-grained binomial moments -/

/-- Explicit matrix binomial moment `𝓑_{1,0} = D₁ (u I - D)⁻¹` (Eq. `\eqref{LowBM}`). -/
theorem hierarchicalSolver_one_zero (R : GeneExpressionRates S) :
    hierarchicalSolver R 1 0 = R.D₁ * (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ := by
  rw [hierarchicalSolver_eq R (by omega)]; simp [hierarchicalSolver_zero_zero]

/-- Explicit matrix binomial moment `𝓑_{0,1} = v D₁ (u I - D)⁻¹ (δ I - D)⁻¹`
(Eq. `\eqref{LowBM}`). -/
theorem hierarchicalSolver_zero_one (R : GeneExpressionRates S) :
    hierarchicalSolver R 0 1 =
      R.v • (R.D₁ * (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ *
        (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹) := by
  rw [hierarchicalSolver_eq R (by omega), hierarchicalSolver_one_zero]; simp

/-- Explicit matrix binomial moment `𝓑_{2,0} = D₁ (u I - D)⁻¹ D₁ (2u I - D)⁻¹`
(Eq. `\eqref{LowBM}`). -/
theorem hierarchicalSolver_two_zero (R : GeneExpressionRates S) :
    hierarchicalSolver R 2 0 =
      R.D₁ * (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ * R.D₁ *
        ((2 * R.u) • (1 : Matrix S S ℝ) - R.D)⁻¹ := by
  rw [hierarchicalSolver_eq R (by omega), hierarchicalSolver_one_zero]; norm_num

/-- Explicit matrix binomial moment `𝓑_{1,1}` (Eq. `\eqref{LowBM}`). -/
theorem hierarchicalSolver_one_one (R : GeneExpressionRates S) :
    hierarchicalSolver R 1 1 =
      R.v • (R.D₁ * (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ *
        (1 + (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹ * R.D₁ +
          (2 : ℝ) • (R.D₁ * ((2 * R.u) • (1 : Matrix S S ℝ) - R.D)⁻¹)) *
        ((R.u + R.δ) • (1 : Matrix S S ℝ) - R.D)⁻¹) := by
  rw [hierarchicalSolver_eq R (by omega), hierarchicalSolver_zero_one,
    hierarchicalSolver_one_zero, hierarchicalSolver_two_zero]
  set M_u := (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹
  set M_δ := (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹
  set M_2u := ((2 * R.u) • (1 : Matrix S S ℝ) - R.D)⁻¹
  simp only [zero_lt_one, ↓reduceIte, Nat.cast_one, one_mul]
  have h1 : R.v • (R.D₁ * M_u * M_δ) * R.D₁ = R.v • (R.D₁ * M_u * (M_δ * R.D₁)) := by
    rw [smul_mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have h2 : R.v • (R.D₁ * M_u) = R.v • (R.D₁ * M_u * (1 : Matrix S S ℝ)) := by rw [Matrix.mul_one]
  have h3 : (((1 + 1 : ℕ) : ℝ) * R.v) • (R.D₁ * M_u * R.D₁ * M_2u) =
      R.v • (R.D₁ * M_u * ((2 : ℝ) • (R.D₁ * M_2u))) := by
    have htwo : ((1 + 1 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [htwo, mul_comm (2 : ℝ) R.v, mul_smul, Matrix.mul_assoc, ← Matrix.mul_smul]
  rw [h1, h2, h3, ← smul_add, ← smul_add, ← Matrix.mul_add, ← Matrix.mul_add, smul_mul_assoc]
  congr 2; abel

/-- Explicit matrix binomial moment `𝓑_{0,2}` (Eq. `\eqref{LowBM}`). -/
theorem hierarchicalSolver_zero_two (R : GeneExpressionRates S) :
    hierarchicalSolver R 0 2 =
      (R.v ^ 2) • (R.D₁ * (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ *
        (1 + (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹ * R.D₁ +
          (2 : ℝ) • (R.D₁ * ((2 * R.u) • (1 : Matrix S S ℝ) - R.D)⁻¹)) *
        ((R.u + R.δ) • (1 : Matrix S S ℝ) - R.D)⁻¹ *
        ((2 * R.δ) • (1 : Matrix S S ℝ) - R.D)⁻¹) := by
  rw [hierarchicalSolver_eq R (by omega), hierarchicalSolver_one_one]
  simp only [Nat.lt_irrefl, ↓reduceIte, Nat.ofNat_pos, Nat.cast_zero, zero_mul, zero_add,
    Nat.cast_one, one_mul, zero_smul]
  have hden : ((((2 : ℕ) : ℝ) * R.δ) • (1 : Matrix S S ℝ) - R.D)⁻¹ =
      ((2 * R.δ) • (1 : Matrix S S ℝ) - R.D)⁻¹ := by norm_num
  rw [hden, smul_smul, ← sq, smul_mul_assoc]

/-- **Resolvent Column-Sum Identity (Appendix C, Eq. `\eqref{trick}`)**: for every `k > 0`,
`(k I - D)⁻¹ 1 = k⁻¹ 1`. -/
theorem inv_smul_one_sub_generator_mulVec_ones (R : GeneExpressionRates S) {k : ℝ} (hk : 0 < k) :
    ((k • (1 : Matrix S S ℝ) - R.D)⁻¹) *ᵥ (fun _ ↦ (1 : ℝ)) = k⁻¹ • (fun _ ↦ (1 : ℝ)) := by
  set M : Matrix S S ℝ := k • (1 : Matrix S S ℝ) - R.D
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_smul_one_sub_generator R hk)
  have hM1 : M *ᵥ (fun _ ↦ (1 : ℝ)) = k • (fun _ ↦ (1 : ℝ)) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      R.isMarkovGenerator_D.mulVec_const 1, sub_zero]
  have hinv : M⁻¹ *ᵥ (M *ᵥ (fun _ ↦ (1 : ℝ))) = fun _ ↦ (1 : ℝ) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  rw [hM1, Matrix.mulVec_smul] at hinv
  calc M⁻¹ *ᵥ (fun _ ↦ (1 : ℝ)) = k⁻¹ • (k • (M⁻¹ *ᵥ (fun _ ↦ (1 : ℝ)))) := by
        rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
    _ = k⁻¹ • (fun _ ↦ (1 : ℝ)) := by rw [hinv]

/-- Explicit coarse-grained mRNA first binomial moment `B_{1,0} = u⁻¹ (πᵀ D₁ 1)` (Appendix C). -/
theorem coarseBinomialMoment_one_zero (R : GeneExpressionRates S) (π : S → ℝ) :
    coarseBinomialMoment R π 1 0 = (1 / R.u) * (π ⬝ᵥ (R.D₁ *ᵥ fun _ ↦ (1 : ℝ))) := by
  rw [coarseBinomialMoment, coarseBinomialMomentOf, hierarchicalSolver_one_zero,
    ← Matrix.mulVec_mulVec, inv_smul_one_sub_generator_mulVec_ones R R.u_pos,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, one_div]

/-- Explicit coarse-grained protein first binomial moment `B_{0,1} = (v / (u δ)) (πᵀ D₁ 1)`
(Eq. `\eqref{LowBMcoarse}`). -/
theorem coarseBinomialMoment_zero_one (R : GeneExpressionRates S) (π : S → ℝ) :
    coarseBinomialMoment R π 0 1 =
      (R.v / (R.u * R.δ)) * (π ⬝ᵥ (R.D₁ *ᵥ fun _ ↦ (1 : ℝ))) := by
  rw [coarseBinomialMoment, coarseBinomialMomentOf, hierarchicalSolver_zero_one,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    inv_smul_one_sub_generator_mulVec_ones R R.δ_pos, Matrix.mulVec_smul,
    ← Matrix.mulVec_mulVec, inv_smul_one_sub_generator_mulVec_ones R R.u_pos,
    Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Explicit coarse-grained mRNA second binomial moment `B_{2,0}` (Appendix C). -/
theorem coarseBinomialMoment_two_zero (R : GeneExpressionRates S) (π : S → ℝ) :
    coarseBinomialMoment R π 2 0 =
      (1 / (2 * R.u)) *
        (π ⬝ᵥ ((R.D₁ * (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ * R.D₁) *ᵥ fun _ ↦ (1 : ℝ))) := by
  have h2u : 0 < 2 * R.u := by linarith [R.u_pos]
  rw [coarseBinomialMoment, coarseBinomialMomentOf, hierarchicalSolver_two_zero,
    ← Matrix.mulVec_mulVec, inv_smul_one_sub_generator_mulVec_ones R h2u,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, one_div]

/-- Explicit coarse-grained cross binomial moment `B_{1,1}` (Appendix C). -/
theorem coarseBinomialMoment_one_one (R : GeneExpressionRates S) (π : S → ℝ) :
    coarseBinomialMoment R π 1 1 =
      (R.v / (R.u * (R.u + R.δ))) * (π ⬝ᵥ (R.D₁ *ᵥ fun _ ↦ (1 : ℝ))) +
      (R.v / (R.u + R.δ)) *
        (π ⬝ᵥ ((R.D₁ * (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ *
          (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹ * R.D₁) *ᵥ fun _ ↦ (1 : ℝ))) +
      (R.v / (R.u * (R.u + R.δ))) *
        (π ⬝ᵥ ((R.D₁ * (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ * R.D₁) *ᵥ fun _ ↦ (1 : ℝ))) := by
  have huδ : 0 < R.u + R.δ := add_pos R.u_pos R.δ_pos
  have h2u : 0 < 2 * R.u := by linarith [R.u_pos]
  set A := R.D₁ * (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹
  set B := (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹ * R.D₁
  set C := (2 : ℝ) • (R.D₁ * ((2 * R.u) • (1 : Matrix S S ℝ) - R.D)⁻¹)
  set ones : S → ℝ := fun _ ↦ (1 : ℝ)
  have hC1 : C *ᵥ ones = R.u⁻¹ • (R.D₁ *ᵥ ones) := by
    rw [show C = (2 : ℝ) • (R.D₁ * ((2 * R.u) • (1 : Matrix S S ℝ) - R.D)⁻¹) from rfl,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      inv_smul_one_sub_generator_mulVec_ones R h2u, Matrix.mulVec_smul, smul_smul]
    congr 1; field_simp [R.u_pos.ne']
  have hA1 : A *ᵥ ones = R.u⁻¹ • (R.D₁ *ᵥ ones) := by
    rw [show A = R.D₁ * (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ from rfl,
      ← Matrix.mulVec_mulVec, inv_smul_one_sub_generator_mulVec_ones R R.u_pos,
      Matrix.mulVec_smul]
  have hmid : (A * (1 + B + C)) *ᵥ ones =
      R.u⁻¹ • (R.D₁ *ᵥ ones) + (A * B) *ᵥ ones + R.u⁻¹ • ((A * R.D₁) *ᵥ ones) := by
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.add_mulVec, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec (M := A) (N := C), hC1, Matrix.mulVec_smul, hA1,
      Matrix.mulVec_mulVec]
  rw [coarseBinomialMoment, coarseBinomialMomentOf, hierarchicalSolver_one_one,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    inv_smul_one_sub_generator_mulVec_ones R huδ, Matrix.mulVec_smul, hmid,
    dotProduct_smul, dotProduct_smul, dotProduct_add, dotProduct_add,
    dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul, A, B, Matrix.mul_assoc]
  field_simp [R.u_pos.ne', R.δ_pos.ne', huδ.ne']

/-- **Explicit Coarse-Grained Protein Second Binomial Moment (Eq. `\eqref{LowBMcoarse}`)**:
`B_{0,2} = v² / (2 u δ (u + δ)) πᵀ D₁ 1 + v² / (2 δ (u + δ)) πᵀ D₁ (u I - D)⁻¹ (δ I - D)⁻¹ D₁ 1 +`
`v² / (2 u δ (u + δ)) πᵀ D₁ (u I - D)⁻¹ D₁ 1`. -/
theorem coarseBinomialMoment_zero_two (R : GeneExpressionRates S) (π : S → ℝ) :
    coarseBinomialMoment R π 0 2 =
      (R.v ^ 2 / (2 * R.u * R.δ * (R.u + R.δ))) * (π ⬝ᵥ (R.D₁ *ᵥ fun _ ↦ (1 : ℝ))) +
      (R.v ^ 2 / (2 * R.δ * (R.u + R.δ))) *
        (π ⬝ᵥ ((R.D₁ * (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ *
          (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹ * R.D₁) *ᵥ fun _ ↦ (1 : ℝ))) +
      (R.v ^ 2 / (2 * R.u * R.δ * (R.u + R.δ))) *
        (π ⬝ᵥ ((R.D₁ * (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ * R.D₁) *ᵥ fun _ ↦ (1 : ℝ))) := by
  have huδ : 0 < R.u + R.δ := add_pos R.u_pos R.δ_pos
  have h2δ : 0 < 2 * R.δ := by linarith [R.δ_pos]
  have hrel : coarseBinomialMoment R π 0 2 = (R.v / (2 * R.δ)) * coarseBinomialMoment R π 1 1 := by
    rw [coarseBinomialMoment, coarseBinomialMomentOf, hierarchicalSolver_zero_two,
      coarseBinomialMoment, coarseBinomialMomentOf, hierarchicalSolver_one_one,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      inv_smul_one_sub_generator_mulVec_ones R h2δ, Matrix.mulVec_smul,
      Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]; ring
  rw [hrel, coarseBinomialMoment_one_one]
  field_simp [R.u_pos.ne', R.δ_pos.ne', huδ.ne']

end MomentHierarchy

end Papers.arxiv_2509_09122

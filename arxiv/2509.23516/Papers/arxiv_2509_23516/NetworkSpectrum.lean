module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Bilal, "Network-Optimised Spiking
   Neural Network for Event-Driven Networking", arXiv:2509.23516 (v4),
   https://arxiv.org/abs/2509.23516v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2509_23516.Defs
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Block Jacobian Spectrum, Perron-Mode Reduction, and Threshold Collapse

This module formalizes coupling linearisation, Rayleigh projection, complex block-Jacobian
eigenmode reduction, the complex Bilharz--Frank quadratic criterion, Perron-mode threshold
regimes, and the directed four-cycle counterexample for NOS under standard Lean axioms.

## Main declarations

- `nosCouplingCurrent`, `nosCouplingFDeriv`, `hasFDerivAt_nosCouplingCurrent`,
  `linftyVecNorm_linearisedCoupling_le`, `euclideanNorm_linearisedCoupling_le`.
- `perronWeightedDamping`, `perronModeBasis`, `rayleigh_nosBlockJacobian_eq_nosNodeJacobian`,
  `nosBlockJacobian_mulVec_sumElim_const`, `det_sub_nosEffJacobian`,
  `eval_charpoly_nosEffJacobian`, `exists_blockJacobian_eigenvector_iff`.
- `re_neg_of_complex_quadratic_iff`, `isHurwitzStable_nosBlockJacobian_iff_bilharzFrank`,
  `isHurwitzStable_nosBlockJacobian_imp_lt_kStar`,
  `isHurwitzStable_nosBlockJacobian_iff_of_real_spectrum`,
  `isHurwitzStable_nosBlockJacobian_iff_of_isSymm`,
  `isHurwitzStable_nosBlockJacobian_iff_of_dBar_add_nonpos`.
- `c4Matrix`, `perronRoot_c4Matrix`, `c4Matrix_not_isHurwitzStable_of_lt_kStar`.
- `rayleigh_nosBlockJacobian_perronVec`, `nosBlockJacobian_mulVec_perronVec`,
  `exists_symmetric_network_stability_witness`.

## Source correspondence

- `references.tex` (`arXiv:2509.23516v4`): Appendix K.2 (`L1422`--`1440`), Equations (67)--(71)
  (`L1474`--`1516`), Appendix K.6 (`L1792`--`1844`), and Appendix L (`L1930`--`1951`,
  Corollary 1.2).

## Formalization notes

See `## Formalization Notes` in `README.md` for Item 7 (necessity of $g\,\rho(W) < k^\star$,
symmetric and damped equivalences, Bilharz--Frank characterization, and directed $C_4$
counterexample).
-/

public section
namespace Papers.arxiv_2509_23516
open scoped Matrix Matrix.Norms.L2Operator
variable {ι : Type*}

/-! ### Linearisation of synaptic coupling current and induced norm bounds -/
/-- Nonlinear network coupling current $I(v) = g W f_{\mathrm{sat}}(v)$ on a finite node set. -/
noncomputable def nosCouplingCurrent [Fintype ι] (g α κ : ℝ) (W : Matrix ι ι ℝ) (v : ι → ℝ) :
    ι → ℝ := g • (W *ᵥ fun j ↦ fSat α κ (v j))
theorem nosCouplingCurrent_eq [Fintype ι] (g α κ : ℝ) (W : Matrix ι ι ℝ) (v : ι → ℝ) :
    nosCouplingCurrent g α κ W v = g • (W *ᵥ fun j ↦ fSat α κ (v j)) := by rfl
theorem nosCouplingCurrent_def [Fintype ι] (g α κ : ℝ) (W : Matrix ι ι ℝ) :
    nosCouplingCurrent g α κ W = fun v ↦ g • (W *ᵥ fun j ↦ fSat α κ (v j)) := by rfl
@[simp] theorem nosCouplingCurrent_apply [Fintype ι] (g α κ : ℝ) (W : Matrix ι ι ℝ)
    (v : ι → ℝ) (i : ι) :
    nosCouplingCurrent g α κ W v i = g * ∑ j, W i j * fSat α κ (v j) := by rfl
@[simp] theorem nosCouplingCurrent_zero [Fintype ι] (g α κ : ℝ) (W : Matrix ι ι ℝ) :
    nosCouplingCurrent g α κ W 0 = 0 := by ext i; simp [nosCouplingCurrent_apply]
/-- Continuous linear map for the derivative of `nosCouplingCurrent` at `vStar`. -/
noncomputable def nosCouplingFDeriv [Fintype ι] (g α κ : ℝ) (W : Matrix ι ι ℝ)
    (vStar : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i : ι ↦
    ∑ j : ι, (g * W i j * fSatDeriv α κ (vStar j)) • ContinuousLinearMap.proj j
theorem nosCouplingFDeriv_eq [Fintype ι] (g α κ : ℝ) (W : Matrix ι ι ℝ) (vStar : ι → ℝ) :
    nosCouplingFDeriv g α κ W vStar = ContinuousLinearMap.pi fun i : ι ↦
      ∑ j : ι, (g * W i j * fSatDeriv α κ (vStar j)) • ContinuousLinearMap.proj j := by rfl
@[simp] theorem nosCouplingFDeriv_apply [Fintype ι] (g α κ : ℝ) (W : Matrix ι ι ℝ)
    (vStar δv : ι → ℝ) : nosCouplingFDeriv g α κ W vStar δv =
      g • (W *ᵥ fun j ↦ fSatDeriv α κ (vStar j) * δv j) := by
  ext i; simp only [nosCouplingFDeriv, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.smul_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem nosCouplingFDeriv_const_apply [Fintype ι] (g α κ v₀ : ℝ) (W : Matrix ι ι ℝ) (δv : ι → ℝ) :
    nosCouplingFDeriv g α κ W (fun _ ↦ v₀) δv = (g * fSatDeriv α κ v₀) • (W *ᵥ δv) := by
  ext i; simp only [nosCouplingFDeriv_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Differentiability of `nosCouplingCurrent` when `∀ j, 1 + κ * (vStar j) ^ 2 ≠ 0`. -/
theorem hasFDerivAt_nosCouplingCurrent [Fintype ι] (g α κ : ℝ) (W : Matrix ι ι ℝ)
    {vStar : ι → ℝ} (hden : ∀ j, 1 + κ * (vStar j) ^ 2 ≠ 0) :
    HasFDerivAt (nosCouplingCurrent g α κ W) (nosCouplingFDeriv g α κ W vStar) vStar := by
  rw [nosCouplingFDeriv_eq, hasFDerivAt_pi]; intro i; classical
  have hsum : ∀ s : Finset ι, HasFDerivAt (fun v : ι → ℝ ↦ ∑ j ∈ s, g * W i j * fSat α κ (v j))
      (∑ j ∈ s, (g * W i j * fSatDeriv α κ (vStar j)) •
        (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)) vStar := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using hasFDerivAt_const (0 : ℝ) vStar
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      let proj : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
      have hraw : HasFDerivAt (fun v : ι → ℝ ↦ g * W i j * fSat α κ (v j)) _ vStar :=
        ((hasDerivAt_fSat (α := α) (hden j)).comp_hasFDerivAt vStar
          proj.hasFDerivAt).const_mul (g * W i j)
      have hj' : HasFDerivAt (fun v : ι → ℝ ↦ g * W i j * fSat α κ (v j))
          ((g * W i j * fSatDeriv α κ (vStar j)) • proj) vStar := by
        convert hraw using 1; ext w; simp [proj]; ring
      exact (hj'.add ih).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact (hsum Finset.univ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
    simp [nosCouplingCurrent_apply, Finset.mul_sum, mul_assoc])
private lemma linftyVecNorm_smul_mulVec_le [Fintype ι] (c : ℝ) (W : Matrix ι ι ℝ) (u : ι → ℝ) :
    Matrix.linftyVecNorm (c • (W *ᵥ u)) ≤
      |c| * Matrix.linftyOpNorm W * Matrix.linftyVecNorm u := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Matrix.linftyVecNorm_def]
  · rw [Matrix.linftyVecNorm_eq_sup'_of_nonempty]; refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hrow : |(W *ᵥ u) i| ≤ Matrix.linftyOpNorm W * Matrix.linftyVecNorm u :=
      calc |(W *ᵥ u) i| ≤ ∑ j, |W i j * u j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |W i j| * Matrix.linftyVecNorm u := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, Matrix.linftyVecNorm_eq_sup'_of_nonempty]
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (f := fun k : ι ↦ |u k|) (Finset.mem_univ j)) (abs_nonneg (W i j))
        _ = (∑ j, |W i j|) * Matrix.linftyVecNorm u := (Finset.sum_mul _ _ _).symm
        _ ≤ Matrix.linftyOpNorm W * Matrix.linftyVecNorm u := by
          rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
          exact mul_le_mul_of_nonneg_right
            (Finset.le_sup' (f := fun k : ι ↦ ∑ j : ι, |W k j|) (Finset.mem_univ i))
            (Matrix.linftyVecNorm_nonneg u)
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hrow (abs_nonneg c)
/-- Induced $\ell_\infty$ and Euclidean $\ell_2$ bounds on linearised coupling perturbations. -/
theorem linftyVecNorm_linearisedCoupling_le [Fintype ι] (g α κ v₀ : ℝ) (W : Matrix ι ι ℝ)
    (δv : ι → ℝ) : Matrix.linftyVecNorm ((g * fSatDeriv α κ v₀) • (W *ᵥ δv)) ≤
      |g| * Matrix.linftyOpNorm W * |fSatDeriv α κ v₀| * Matrix.linftyVecNorm δv :=
  (linftyVecNorm_smul_mulVec_le (g * fSatDeriv α κ v₀) W δv).trans_eq (by rw [abs_mul]; ring)
theorem euclideanNorm_linearisedCoupling_le [Fintype ι] [DecidableEq ι] (g α κ v₀ : ℝ)
    (W : Matrix ι ι ℝ) (δv : EuclideanSpace ℝ ι) :
    ‖(g * fSatDeriv α κ v₀) • W.toEuclideanLin δv‖ ≤
      |g| * ‖W‖ * |fSatDeriv α κ v₀| * ‖δv‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left (W.l2_opNorm_mulVec δv) (by positivity)).trans_eq (by ring)

/-! ### Heterogeneous Rayleigh projection and complex block-Jacobian spectrum -/
/-- Mode-weighted average damping $\bar d = \frac{1}{\phi \cdot \phi} \sum_i \phi_i^2 d_i$. -/
noncomputable def perronWeightedDamping [Fintype ι] (dVec φ : ι → ℝ) : ℝ :=
  (∑ i, φ i ^ 2 * dVec i) / (φ ⬝ᵥ φ)
theorem perronWeightedDamping_eq [Fintype ι] (dVec φ : ι → ℝ) :
    perronWeightedDamping dVec φ = (∑ i, φ i ^ 2 * dVec i) / (φ ⬝ᵥ φ) := by rfl
theorem perronWeightedDamping_const [Fintype ι] (dBar : ℝ) {φ : ι → ℝ} (hφ : φ ⬝ᵥ φ ≠ 0) :
    perronWeightedDamping (fun _ : ι ↦ dBar) φ = dBar := by
  rw [perronWeightedDamping_eq, ← Finset.sum_mul, show (∑ i, φ i ^ 2) = φ ⬝ᵥ φ by
    simp [dotProduct, sq], mul_div_cancel_left₀ dBar hφ]
/-- Two-dimensional $(v, u)$ mode basis `(Sum.elim φ 0, Sum.elim 0 φ)` on `ι ⊕ ι`. -/
def perronModeBasis (φ : ι → ℝ) (p : Fin 2) : ι ⊕ ι → ℝ :=
  if p = 0 then Sum.elim φ (0 : ι → ℝ) else Sum.elim (0 : ι → ℝ) φ
theorem perronModeBasis_eq (φ : ι → ℝ) (p : Fin 2) : perronModeBasis φ p =
    if p = 0 then Sum.elim φ (0 : ι → ℝ) else Sum.elim (0 : ι → ℝ) φ := by rfl
@[simp] theorem perronModeBasis_zero (φ : ι → ℝ) :
    perronModeBasis φ 0 = Sum.elim φ (0 : ι → ℝ) := by rfl
@[simp] theorem perronModeBasis_one (φ : ι → ℝ) :
    perronModeBasis φ 1 = Sum.elim (0 : ι → ℝ) φ := by rfl
private lemma sumElim_dotProduct [Fintype ι] (u₁ u₂ v₁ v₂ : ι → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by simp [dotProduct]
private lemma blockJacobian_mulVec_sumElim [Fintype ι] [DecidableEq ι] (dVec : ι → ℝ)
    (G : Matrix ι ι ℝ) (a b μ : ℝ) (u v : ι → ℝ) :
    nosBlockJacobian dVec G a b μ *ᵥ Sum.elim u v =
      Sum.elim (Matrix.diagonal dVec *ᵥ u + G *ᵥ u - v) ((a * b) • u - (a + μ) • v) := by
  rw [nosBlockJacobian_eq, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  ext x; cases x <;>
    { simp [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]; ring }
/-- Heterogeneous Rayleigh quotient projection of `nosBlockJacobian` onto `perronModeBasis φ`. -/
theorem rayleigh_nosBlockJacobian_eq_nosNodeJacobian [Fintype ι] [DecidableEq ι]
    (dVec : ι → ℝ) {W : Matrix ι ι ℝ} {φ : ι → ℝ} {ρ : ℝ} (g a b μ : ℝ)
    (hφ : φ ⬝ᵥ φ ≠ 0) (heig : W *ᵥ φ = ρ • φ) :
    (Matrix.of fun p q : Fin 2 ↦ (perronModeBasis φ p ⬝ᵥ
      (nosBlockJacobian dVec (g • W) a b μ *ᵥ perronModeBasis φ q)) / (φ ⬝ᵥ φ)) =
      nosNodeJacobian (perronWeightedDamping dVec φ + g * ρ) a b μ := by
  ext p q; rw [Matrix.of_apply]; fin_cases p <;> fin_cases q
  · simp only [Fin.zero_eta, perronModeBasis_zero, nosNodeJacobian_zero_zero,
      blockJacobian_mulVec_sumElim, sub_zero, sumElim_dotProduct, zero_dotProduct, add_zero,
      dotProduct_add, Matrix.smul_mulVec, heig, dotProduct_smul, smul_eq_mul]
    have hdiag : φ ⬝ᵥ (Matrix.diagonal dVec *ᵥ φ) = ∑ i, φ i ^ 2 * dVec i := by
      simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiag, add_div, perronWeightedDamping_eq, ← mul_assoc, mul_div_cancel_right₀ _ hφ]
  · simp [blockJacobian_mulVec_sumElim, neg_div, div_self hφ]
  · simp [blockJacobian_mulVec_sumElim, mul_div_cancel_right₀ _ hφ]
  · simp [blockJacobian_mulVec_sumElim, neg_div, mul_div_cancel_right₀ _ hφ]
/-- Invariant-subspace action of `nosBlockJacobian` on `span {(φ, 0), (0, φ)}` at `dBar`. -/
theorem nosBlockJacobian_mulVec_sumElim_const [Fintype ι] [DecidableEq ι]
    (dBar g a b μ : ℝ) {W : Matrix ι ι ℝ} {φ : ι → ℝ} {ρ : ℝ} (heig : W *ᵥ φ = ρ • φ)
    (c₁ c₂ : ℝ) :
    nosBlockJacobian (fun _ : ι ↦ dBar) (g • W) a b μ *ᵥ Sum.elim (c₁ • φ) (c₂ • φ) =
      Sum.elim (((nosNodeJacobian (dBar + g * ρ) a b μ *ᵥ ![c₁, c₂]) 0) • φ)
        (((nosNodeJacobian (dBar + g * ρ) a b μ *ᵥ ![c₁, c₂]) 1) • φ) := by
  rw [blockJacobian_mulVec_sumElim]; ext x; cases x with
  | inl i =>
    simp only [Sum.elim_inl, Matrix.mulVec_smul, Matrix.smul_mulVec, heig, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, nosNodeJacobian_zero_zero, nosNodeJacobian_zero_one]; ring
  | inr i =>
    simp only [Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      nosNodeJacobian_one_zero, nosNodeJacobian_one_one]; ring
/-- Characteristic determinant and polynomial evaluation of `nosEffJacobian dBar g a b μ ω`. -/
theorem det_sub_nosEffJacobian (dBar g a b μ : ℝ) (ω s : ℂ) :
    (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - nosEffJacobian dBar g a b μ ω).det =
      (s - ((dBar : ℂ) + (g : ℂ) * ω)) * (s + ((a + μ : ℝ) : ℂ)) + ((a * b : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  have h01 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, h01, h10,
    nosEffJacobian_zero_zero, nosEffJacobian_zero_one, nosEffJacobian_one_zero,
    nosEffJacobian_one_one, smul_eq_mul, mul_one, mul_zero]; ring
theorem eval_charpoly_nosEffJacobian (dBar g a b μ : ℝ) (ω s : ℂ) :
    (nosEffJacobian dBar g a b μ ω).charpoly.eval s =
      (s - ((dBar : ℂ) + (g : ℂ) * ω)) * (s + ((a + μ : ℝ) : ℂ)) + ((a * b : ℝ) : ℂ) := by
  rw [Matrix.eval_charpoly, show Matrix.scalar (Fin 2) s = s • (1 : Matrix (Fin 2) (Fin 2) ℂ) by
    ext i j; by_cases h : i = j <;> simp [h], det_sub_nosEffJacobian]
private lemma exists_complex_eigenvector [Fintype ι] [Nonempty ι] (W : Matrix ι ι ℝ) :
    ∃ ω : ℂ, ∃ v : ι → ℂ, v ≠ 0 ∧ (W.map (algebraMap ℝ ℂ)) *ᵥ v = ω • v := by
  classical
  set Wc : Matrix ι ι ℂ := W.map (algebraMap ℝ ℂ)
  have hdeg : Wc.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree Wc.charpoly_monic.ne_zero,
      Matrix.charpoly_natDegree_eq_dim]; exact_mod_cast Fintype.card_pos.ne'
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root Wc.charpoly hdeg
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hω
  obtain ⟨v, hv0, hv⟩ := hω; refine ⟨ω, v, hv0, (sub_eq_zero.mp ?_).symm⟩
  simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hv
private lemma blockJacobian_map_mulVec_sumElim [Fintype ι] [DecidableEq ι]
    (dBar g a b μ : ℝ) (W : Matrix ι ι ℝ) (z₁ z₂ : ι → ℂ) :
    (nosBlockJacobian (fun _ : ι ↦ dBar) (g • W) a b μ).map (algebraMap ℝ ℂ) *ᵥ
        Sum.elim z₁ z₂ =
      Sum.elim ((dBar : ℂ) • z₁ + (g : ℂ) • ((W.map (algebraMap ℝ ℂ)) *ᵥ z₁) - z₂)
        (((a * b : ℝ) : ℂ) • z₁ - ((a + μ : ℝ) : ℂ) • z₂) := by
  rw [nosBlockJacobian_eq, Matrix.fromBlocks_map, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  have hsmul (c : ℝ) (M : Matrix ι ι ℝ) :
      (c • M).map (algebraMap ℝ ℂ) = (c : ℂ) • M.map (algebraMap ℝ ℂ) := by ext i j; simp
  ext x; cases x with
  | inl i =>
    rw [Sum.elim_inl, Matrix.map_add _ (map_add _), hsmul, Matrix.diagonal_map (map_zero _),
      Matrix.map_neg _ (map_neg _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]; simp [sub_eq_add_neg]
  | inr i =>
    rw [Sum.elim_inr, hsmul, hsmul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]; simp; ring

/-- Exact complex eigenpair decomposition of `nosBlockJacobian` via eigenmodes of `W`. -/
theorem exists_blockJacobian_eigenvector_iff [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (dBar g a b μ : ℝ) (W : Matrix ι ι ℝ) (s : ℂ) :
    (∃ z : ι ⊕ ι → ℂ, z ≠ 0 ∧
      (nosBlockJacobian (fun _ : ι ↦ dBar) (g • W) a b μ).map (algebraMap ℝ ℂ) *ᵥ z = s • z) ↔
      ∃ ω : ℂ, (∃ v : ι → ℂ, v ≠ 0 ∧ (W.map (algebraMap ℝ ℂ)) *ᵥ v = ω • v) ∧
        (s - ((dBar : ℂ) + (g : ℂ) * ω)) * (s + ((a + μ : ℝ) : ℂ)) + ((a * b : ℝ) : ℂ) = 0 := by
  set Wc : Matrix ι ι ℂ := W.map (algebraMap ℝ ℂ)
  set A : ℂ := ((a + μ : ℝ) : ℂ); set AB : ℂ := ((a * b : ℝ) : ℂ)
  constructor
  · rintro ⟨z, hz0, hz⟩; obtain ⟨ω₀, v₀, hv₀, heig₀⟩ := exists_complex_eigenvector W
    set z₁ : ι → ℂ := z ∘ Sum.inl; set z₂ : ι → ℂ := z ∘ Sum.inr
    have hzeq : Sum.elim z₁ z₂ = z := Sum.elim_comp_inl_inr z
    rw [← hzeq, blockJacobian_map_mulVec_sumElim] at hz
    have hrow1 : (dBar : ℂ) • z₁ + (g : ℂ) • (Wc *ᵥ z₁) - z₂ = s • z₁ :=
      funext fun i ↦ congrFun (congrArg (· ∘ Sum.inl) hz) i
    have hrow2' : (s + A) • z₂ = AB • z₁ := funext fun i ↦ by
      have hi := congrFun (congrArg (· ∘ Sum.inr) hz) i
      simp only [Function.comp_apply, Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        at hi ⊢; linear_combination -hi
    have hz12 : z₁ ≠ 0 ∨ z₂ ≠ 0 := by
      by_contra hboth; push Not at hboth; apply hz0
      rw [← hzeq, hboth.1, hboth.2]; ext x; cases x <;> rfl
    by_cases hsA : s + A = 0
    · rw [hsA, zero_smul] at hrow2'
      by_cases hAB : AB = 0
      · exact ⟨ω₀, ⟨v₀, hv₀, heig₀⟩, by rw [hsA, hAB, mul_zero, add_zero]⟩
      · exfalso
        have hz1 : z₁ = 0 := funext fun i ↦
          (mul_eq_zero.mp (by simpa using congrFun hrow2'.symm i)).resolve_left hAB
        rw [hz1, Matrix.mulVec_zero, smul_zero, smul_zero, smul_zero, add_zero, zero_sub,
          neg_eq_zero] at hrow1; exact hz12.elim (· hz1) (· hrow1)
    · have hz1 : z₁ ≠ 0 := fun hz1_zero ↦ by
        rw [hz1_zero, smul_zero] at hrow2'
        exact hz12.elim (· hz1_zero) (· (funext fun i ↦
          (mul_eq_zero.mp (by simpa using congrFun hrow2' i)).resolve_left hsA))
      have hcomb : ((s + A) * (g : ℂ)) • (Wc *ᵥ z₁) =
          ((s - (dBar : ℂ)) * (s + A) + AB) • z₁ := funext fun i ↦ by
        have h1 := congrFun hrow1 i; have h2 := congrFun hrow2' i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
        linear_combination (s + A) * h1 + h2
      by_cases hg0 : g = 0
      · subst hg0; simp only [Complex.ofReal_zero, mul_zero, zero_smul] at hcomb
        obtain ⟨i₀, hi₀⟩ : ∃ i₀, z₁ i₀ ≠ 0 := Function.ne_iff.mp hz1
        have hquad : (s - (dBar : ℂ)) * (s + A) + AB = 0 :=
          (mul_eq_zero.mp (by simpa using congrFun hcomb.symm i₀)).resolve_right hi₀
        exact ⟨ω₀, ⟨v₀, hv₀, heig₀⟩, by simpa using hquad⟩
      · have hgC : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg0
        set ω : ℂ := ((s - (dBar : ℂ)) * (s + A) + AB) / ((s + A) * (g : ℂ))
        refine ⟨ω, ⟨z₁, hz1, funext fun i ↦ ?_⟩, by dsimp [ω]; field_simp [hsA, hgC]; ring⟩
        have hi := congrFun hcomb i; simp only [Pi.smul_apply, smul_eq_mul, ω] at hi ⊢
        rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hsA hgC)]; linear_combination hi
  · rintro ⟨ω, ⟨v, hv0, heig⟩, hquad⟩
    by_cases hsA : s + A = 0
    · have hAB : AB = 0 := by rw [hsA, mul_zero, zero_add] at hquad; exact hquad
      refine ⟨Sum.elim v (((dBar : ℂ) + (g : ℂ) * ω - s) • v),
        fun h0 ↦ hv0 (funext fun i ↦ congrFun (congrArg (· ∘ Sum.inl) h0) i), ?_⟩
      rw [blockJacobian_map_mulVec_sumElim, heig]; ext x; cases x with
      | inl i =>
        simp only [Sum.elim_inl, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      | inr i =>
        change AB * v i - A * (((dBar : ℂ) + (g : ℂ) * ω - s) * v i) =
          s * (((dBar : ℂ) + (g : ℂ) * ω - s) * v i)
        rw [hAB, zero_mul, zero_sub]
        linear_combination -(v i * ((dBar : ℂ) + (g : ℂ) * ω - s)) * hsA
    · refine ⟨Sum.elim ((s + A) • v) (AB • v), fun h0 ↦ ?_, ?_⟩
      · obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := Function.ne_iff.mp hv0
        exact mul_ne_zero hsA hi₀ (by simpa using congrFun (congrArg (· ∘ Sum.inl) h0) i₀)
      · rw [blockJacobian_map_mulVec_sumElim, Matrix.mulVec_smul, heig]; ext x; cases x with
        | inl i =>
          simp only [Sum.elim_inl, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination -(v i) * hquad
        | inr i => simp only [Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-! ### Complex Bilharz--Frank quadratic criterion and Perron-mode threshold -/

/-- Complex Bilharz--Frank Hurwitz criterion for a monic complex quadratic polynomial. -/
theorem re_neg_of_complex_quadratic_iff (p₁ q₁ p₂ q₂ : ℝ) :
    (∀ s : ℂ, s ^ 2 + (⟨p₁, q₁⟩ : ℂ) * s + (⟨p₂, q₂⟩ : ℂ) = 0 → s.re < 0) ↔
      0 < p₁ ∧ 0 < p₁ * (p₁ * p₂ + q₁ * q₂) - q₂ ^ 2 := by
  set B : ℝ := p₁ * (p₁ * p₂ + q₁ * q₂) - q₂ ^ 2
  set Q : ℝ → ℝ := fun x ↦
    (x ^ 2 + p₁ * x + p₂) * (2 * x + p₁) ^ 2 + (q₁ * x + q₂) * (q₁ * x + p₁ * q₁ - q₂)
  have hQ_elim (x y : ℝ) : (x ^ 2 - y ^ 2 + p₁ * x - q₁ * y + p₂) * (2 * x + p₁) ^ 2 +
      ((2 * x + p₁) * y + (q₁ * x + q₂)) * ((2 * x + p₁) * y + q₁ * x + p₁ * q₁ - q₂) = Q x := by
    dsimp [Q]; ring
  have hQ_pos_form (x : ℝ) : p₁ ^ 2 * Q x = 4 * p₁ ^ 2 * x ^ 4 + 8 * p₁ ^ 3 * x ^ 3 +
      (5 * p₁ ^ 4 + 4 * B + (p₁ * q₁ - 2 * q₂) ^ 2) * x ^ 2 +
      p₁ * (p₁ ^ 4 + 4 * B + (p₁ * q₁ - 2 * q₂) ^ 2) * x + p₁ ^ 2 * B := by dsimp [Q, B]; ring
  have hroot_re_im (x y : ℝ) :
      (⟨x, y⟩ : ℂ) ^ 2 + (⟨p₁, q₁⟩ : ℂ) * (⟨x, y⟩ : ℂ) + (⟨p₂, q₂⟩ : ℂ) = 0 ↔
        x ^ 2 - y ^ 2 + p₁ * x - q₁ * y + p₂ = 0 ∧ (2 * x + p₁) * y + (q₁ * x + q₂) = 0 := by
    rw [Complex.ext_iff]; simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.zero_re, Complex.zero_im]
    exact ⟨fun ⟨hr, hi⟩ ↦ ⟨by linear_combination hr, by linear_combination hi⟩,
      fun ⟨hr, hi⟩ ↦ ⟨by linear_combination hr, by linear_combination hi⟩⟩
  constructor
  · intro hstab
    have hp₁ : 0 < p₁ := by
      set bc : ℂ := ⟨p₁, q₁⟩; set cc : ℂ := ⟨p₂, q₂⟩
      set Pδ : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C (bc ^ 2 - 4 * cc)
      have hmon : Pδ.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
      have hdeg : Pδ.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hmon.ne_zero, Polynomial.natDegree_X_pow_sub_C]
        norm_num
      obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_root Pδ hdeg
      have hδ_sq : δ ^ 2 = bc ^ 2 - 4 * cc :=
        sub_eq_zero.mp (by simpa [Polynomial.IsRoot.def, Pδ] using hδ)
      set s₁ : ℂ := (-bc + δ) / 2; set s₂ : ℂ := (-bc - δ) / 2
      have hre1 : s₁.re < 0 := hstab s₁ (by dsimp [s₁]; linear_combination (1 / 4 : ℂ) * hδ_sq)
      have hre2 : s₂.re < 0 := hstab s₂ (by dsimp [s₂]; linear_combination (1 / 4 : ℂ) * hδ_sq)
      linarith [show s₁.re + s₂.re = -p₁ by
        simpa [bc] using congrArg Complex.re (show s₁ + s₂ = -bc by dsimp [s₁, s₂]; ring)]
    refine ⟨hp₁, ?_⟩; by_contra hB_le; push Not at hB_le
    have hQ0 : Q 0 ≤ 0 := by linarith [show Q 0 = B by dsimp [Q, B]; ring]
    set M : ℝ := 1 + |p₂| + (1 + p₁) * q₂ ^ 2
    have hM_ge_one : 1 ≤ M := by linarith [show 0 ≤ |p₂| + (1 + p₁) * q₂ ^ 2 by positivity]
    have hQM_pos : 0 < Q M := by
      have hp₂_lo : -|p₂| ≤ p₂ := neg_abs_le p₂; have hM_sq : M ≤ M ^ 2 := by nlinarith
      have hnn_q : 0 ≤ (1 + p₁) * q₂ ^ 2 := by positivity
      have hterm1 : 1 + (1 + p₁) * q₂ ^ 2 ≤ M ^ 2 + p₁ * M + p₂ := by nlinarith [abs_nonneg p₂]
      have hprod1 : (1 + (1 + p₁) * q₂ ^ 2) * 4 ≤ (M ^ 2 + p₁ * M + p₂) * (2 * M + p₁) ^ 2 :=
        mul_le_mul hterm1 (by nlinarith) (by norm_num) (by linarith)
      have hident : (q₁ * M + q₂) * (q₁ * M + p₁ * q₁ - q₂) + (1 + p₁) * q₂ ^ 2 =
          q₁ ^ 2 * M ^ 2 + p₁ * q₁ ^ 2 * (M - 1 / 4) + p₁ * (q₁ / 2 + q₂) ^ 2 := by ring
      have hM4 : 0 ≤ M - 1 / 4 := by linarith
      have hnn : 0 ≤ q₁ ^ 2 * M ^ 2 + p₁ * q₁ ^ 2 * (M - 1 / 4) + p₁ * (q₁ / 2 + q₂) ^ 2 :=
        by positivity
      dsimp [Q]; linarith
    obtain ⟨x, hx_mem, hx_root⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ M)
      (show Continuous Q by dsimp [Q]; fun_prop).continuousOn ⟨hQ0, hQM_pos.le⟩
    have h2x_pos : 0 < 2 * x + p₁ := by linarith [hx_mem.1]
    set y : ℝ := -(q₁ * x + q₂) / (2 * x + p₁)
    have him : (2 * x + p₁) * y + (q₁ * x + q₂) = 0 := by
      dsimp [y]; field_simp [h2x_pos.ne']; ring
    have hre : x ^ 2 - y ^ 2 + p₁ * x - q₁ * y + p₂ = 0 := by
      have helim := hQ_elim x y; rw [him, zero_mul, add_zero, hx_root] at helim
      exact (mul_eq_zero.mp helim).resolve_right (pow_ne_zero 2 h2x_pos.ne')
    linarith [hx_mem.1, hstab ⟨x, y⟩ ((hroot_re_im x y).mpr ⟨hre, him⟩)]
  · rintro ⟨hp₁, hB⟩ s hs; by_contra hx_nn; push Not at hx_nn
    obtain ⟨hre, him⟩ := (hroot_re_im s.re s.im).mp hs
    have hQx : Q s.re = 0 := by
      have helim := hQ_elim s.re s.im
      rw [hre, him, zero_mul, zero_mul, add_zero] at helim; exact helim.symm
    have hpos_val : 0 < p₁ ^ 2 * Q s.re := by
      rw [hQ_pos_form s.re]
      linarith [show 0 ≤ 4 * p₁ ^ 2 * s.re ^ 4 by positivity,
        show 0 ≤ 8 * p₁ ^ 3 * s.re ^ 3 by positivity,
        show 0 ≤ (5 * p₁ ^ 4 + 4 * B + (p₁ * q₁ - 2 * q₂) ^ 2) * s.re ^ 2 by positivity,
        show 0 ≤ p₁ * (p₁ ^ 4 + 4 * B + (p₁ * q₁ - 2 * q₂) ^ 2) * s.re by positivity,
        show 0 < p₁ ^ 2 * B by positivity]
    rw [hQx, mul_zero] at hpos_val; exact lt_irrefl 0 hpos_val

private lemma re_neg_of_nosEffQuadratic_iff (dBar g a b μ : ℝ) (ω : ℂ) :
    (∀ s : ℂ,
      (s - ((dBar : ℂ) + (g : ℂ) * ω)) * (s + ((a + μ : ℝ) : ℂ)) + ((a * b : ℝ) : ℂ) = 0 →
        s.re < 0) ↔ dBar + g * ω.re < a + μ ∧
      0 < (a + μ - (dBar + g * ω.re)) ^ 2 * (a * b - (a + μ) * (dBar + g * ω.re)) -
          (a + μ) * (dBar + g * ω.re) * g ^ 2 * ω.im ^ 2 := by
  let p₁ : ℝ := a + μ - (dBar + g * ω.re); let q₁ : ℝ := -g * ω.im
  let p₂ : ℝ := a * b - (a + μ) * (dBar + g * ω.re); let q₂ : ℝ := -(a + μ) * g * ω.im
  have hpoly (s : ℂ) :
      (s - ((dBar : ℂ) + (g : ℂ) * ω)) * (s + ((a + μ : ℝ) : ℂ)) + ((a * b : ℝ) : ℂ) =
        s ^ 2 + (⟨p₁, q₁⟩ : ℂ) * s + (⟨p₂, q₂⟩ : ℂ) := by
    apply Complex.ext <;> simp [sq, p₁, q₁, p₂, q₂] <;> ring
  have hBF : p₁ * (p₁ * p₂ + q₁ * q₂) - q₂ ^ 2 =
      (a + μ - (dBar + g * ω.re)) ^ 2 * (a * b - (a + μ) * (dBar + g * ω.re)) -
        (a + μ) * (dBar + g * ω.re) * g ^ 2 * ω.im ^ 2 := by dsimp [p₁, q₁, p₂, q₂]; ring
  simp_rw [hpoly]; rw [re_neg_of_complex_quadratic_iff, hBF]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by dsimp [p₁] at h1; linarith, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by dsimp [p₁]; linarith, h2⟩⟩

/-- Exact complex-eigenmode Bilharz--Frank Hurwitz characterization for `nosBlockJacobian`. -/
theorem isHurwitzStable_nosBlockJacobian_iff_bilharzFrank [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (dBar g a b μ : ℝ) (W : Matrix ι ι ℝ) :
    (nosBlockJacobian (fun _ : ι ↦ dBar) (g • W) a b μ).IsHurwitzStable ↔
      ∀ ω : ℂ, (∃ v : ι → ℂ, v ≠ 0 ∧ (W.map (algebraMap ℝ ℂ)) *ᵥ v = ω • v) →
        dBar + g * ω.re < a + μ ∧
          0 < (a + μ - (dBar + g * ω.re)) ^ 2 * (a * b - (a + μ) * (dBar + g * ω.re)) -
              (a + μ) * (dBar + g * ω.re) * g ^ 2 * ω.im ^ 2 := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  refine ⟨fun hstab ω heig ↦ ?_, fun hBF s z hz0 hz ↦ ?_⟩
  · rw [← re_neg_of_nosEffQuadratic_iff]; intro s hs
    obtain ⟨z, hz0, hz⟩ :=
      (exists_blockJacobian_eigenvector_iff dBar g a b μ W s).mpr ⟨ω, heig, hs⟩
    exact hstab s z hz0 hz
  · obtain ⟨ω, heig, hs⟩ :=
      (exists_blockJacobian_eigenvector_iff dBar g a b μ W s).mp ⟨z, hz0, hz⟩
    exact (re_neg_of_nosEffQuadratic_iff dBar g a b μ ω).mpr (hBF ω heig) s hs
private lemma exists_perronRoot_complex_eigenvector [Fintype ι] [Nonempty ι] {W : Matrix ι ι ℝ}
    (hW : ∀ i j, 0 ≤ W i j) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ (W.map (algebraMap ℝ ℂ)) *ᵥ v = (Matrix.perronRoot W : ℂ) • v := by
  obtain ⟨r, hr0, hspec, u, _, hu0, hWu⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hW
  have hr_eq : r = Matrix.perronRoot W :=
    (ENNReal.ofReal_eq_ofReal_iff hr0 (Matrix.perronRoot_nonneg W)).mp
      (hspec.symm.trans (Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot W).symm)
  subst hr_eq; refine ⟨fun i ↦ (u i : ℂ), fun h0 ↦ hu0 (funext fun i ↦
    Complex.ofReal_eq_zero.mp (congrFun h0 i)), funext fun i ↦ ?_⟩
  change ∑ j : ι, (W i j : ℂ) * (u j : ℂ) = (Matrix.perronRoot W : ℂ) * (u i : ℂ)
  exact_mod_cast congrFun hWu i
private lemma norm_le_perronRoot_of_complex_eigenvector [Fintype ι] {W : Matrix ι ι ℝ} {ω : ℂ}
    (heig : ∃ v : ι → ℂ, v ≠ 0 ∧ (W.map (algebraMap ℝ ℂ)) *ᵥ v = ω • v) :
    ‖ω‖ ≤ Matrix.perronRoot W := by
  classical
  obtain ⟨v, hv0, hWv⟩ := heig
  have hmem : ω ∈ spectrum ℂ (W.map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv0, hWv⟩
  have hle : (‖ω‖₊ : ENNReal) ≤ spectralRadius ℂ (W.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ _) ↦ (‖z‖₊ : ENNReal)) ω hmem
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot W, ENNReal.coe_nnreal_eq,
    coe_nnNorm] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg W)).mp hle

/-- Unconditional Perron-mode necessity and `netMargin` positivity for `W ≥ 0`, `0 < a + μ`. -/
theorem isHurwitzStable_nosBlockJacobian_imp_lt_kStar [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {dBar g a b μ : ℝ} {W : Matrix ι ι ℝ} (hW : ∀ i j, 0 ≤ W i j) (haμ : 0 < a + μ)
    (hstab : (nosBlockJacobian (fun _ : ι ↦ dBar) (g • W) a b μ).IsHurwitzStable) :
    g * Matrix.perronRoot W < kStar dBar a b μ := by
  have hBF := (isHurwitzStable_nosBlockJacobian_iff_bilharzFrank dBar g a b μ W).mp hstab
    (Matrix.perronRoot W : ℂ) (exists_perronRoot_complex_eigenvector hW)
  simp only [Complex.ofReal_re, Complex.ofReal_im, sq_eq_zero_iff.mpr rfl, mul_zero, sub_zero]
    at hBF
  have hsq_pos : 0 < (a + μ - (dBar + g * Matrix.perronRoot W)) ^ 2 :=
    sq_pos_of_pos (by linarith [hBF.1])
  have hdet : 0 < a * b - (a + μ) * (dBar + g * Matrix.perronRoot W) := by nlinarith [hBF.2]
  rw [kStar_eq, lt_min_iff]
  exact ⟨by linarith [hBF.1], by rw [lt_sub_iff_add_lt, lt_div_iff₀ haμ]; linarith⟩
theorem netMargin_pos_of_isHurwitzStable_nosBlockJacobian [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {α κ β lam χ a b μ g vStar : ℝ} {W : Matrix ι ι ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (haμ : 0 < a + μ) (hstab : (nosBlockJacobian
      (fun _ : ι ↦ nosDamping (fSatDeriv α κ vStar) β lam χ) (g • W) a b μ).IsHurwitzStable) :
    0 < netMargin α κ β lam χ a b μ g (Matrix.perronRoot W) vStar := by
  have hk := isHurwitzStable_nosBlockJacobian_imp_lt_kStar hW haμ hstab
  rw [kStar_eq, lt_min_iff, nosDamping_eq] at hk; rw [netMargin_eq, netDrain_eq]; linarith [hk.2]

private lemma mode_real_bounds_of_lt_kStar {dBar g a b μ u : ℝ} (haμ : 0 < a + μ)
    (hgu : g * u < kStar dBar a b μ) : dBar + g * u < a + μ ∧
      0 < (a + μ - (dBar + g * u)) ^ 2 * (a * b - (a + μ) * (dBar + g * u)) := by
  rw [kStar_eq, lt_min_iff] at hgu
  have h1 : dBar + g * u < a + μ := by linarith [hgu.1]
  have hlt : dBar + g * u < a * b / (a + μ) := by linarith [hgu.2]
  rw [lt_div_iff₀ haμ] at hlt; exact ⟨h1, mul_pos (sq_pos_of_pos (by linarith)) (by linarith)⟩

/-- Exact Perron-threshold equivalence for nonnegative networks with purely real spectrum. -/
theorem isHurwitzStable_nosBlockJacobian_iff_of_real_spectrum [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {dBar g a b μ : ℝ} {W : Matrix ι ι ℝ} (hW : ∀ i j, 0 ≤ W i j) (hg : 0 ≤ g)
    (haμ : 0 < a + μ)
    (hreal : ∀ ω : ℂ, (∃ v : ι → ℂ, v ≠ 0 ∧ (W.map (algebraMap ℝ ℂ)) *ᵥ v = ω • v) → ω.im = 0) :
    (nosBlockJacobian (fun _ : ι ↦ dBar) (g • W) a b μ).IsHurwitzStable ↔
      g * Matrix.perronRoot W < kStar dBar a b μ := by
  refine ⟨isHurwitzStable_nosBlockJacobian_imp_lt_kStar hW haμ, fun hk ↦ ?_⟩
  rw [isHurwitzStable_nosBlockJacobian_iff_bilharzFrank]; intro ω heig
  have hre_le : ω.re ≤ Matrix.perronRoot W :=
    (Complex.re_le_norm ω).trans (norm_le_perronRoot_of_complex_eigenvector heig)
  obtain ⟨h1, hpos⟩ := mode_real_bounds_of_lt_kStar haμ
    ((mul_le_mul_of_nonneg_left hre_le hg).trans_lt hk)
  rw [hreal ω heig]; exact ⟨h1, by simpa using hpos⟩

private lemma im_eq_zero_of_isSymm_eigenvector [Fintype ι] {W : Matrix ι ι ℝ} (hSymm : W.IsSymm)
    {ω : ℂ} (heig : ∃ v : ι → ℂ, v ≠ 0 ∧ (W.map (algebraMap ℝ ℂ)) *ᵥ v = ω • v) : ω.im = 0 := by
  obtain ⟨v, hv0, hWv⟩ := heig; let S : ℂ := star v ⬝ᵥ ((W.map (algebraMap ℝ ℂ)) *ᵥ v)
  have hS_eig : S = ω * (star v ⬝ᵥ v) := by
    dsimp only [S]; rw [hWv, dotProduct_smul, smul_eq_mul, mul_comm]
  have hS_conj : star S = S := by
    dsimp only [S]
    change star (∑ i : ι, star (v i) * ∑ j : ι, (W i j : ℂ) * v j) =
      ∑ i : ι, star (v i) * ∑ j : ι, (W i j : ℂ) * v j
    simp only [star_sum, star_mul', RCLike.star_def, RingHomCompTriple.comp_apply,
      RingHom.id_apply, Complex.conj_ofReal, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hSymm.apply i j]; ring
  have hvv_eq : star v ⬝ᵥ v = ∑ i : ι, ((Complex.normSq (v i) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, Complex.mul_conj]
  have hvv_conj : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := by
    rw [hvv_eq, star_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hvv_ne : star v ⬝ᵥ v ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := Function.ne_iff.mp hv0
    have hpos : 0 < ∑ i : ι, Complex.normSq (v i) := lt_of_lt_of_le (Complex.normSq_pos.mpr hi₀)
      (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (v j)) (Finset.mem_univ i₀))
    rw [hvv_eq, ← Complex.ofReal_sum]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [hS_eig, star_mul', hvv_conj] at hS_conj
  exact Complex.conj_eq_iff_im.mp (mul_right_cancel₀ hvv_ne hS_conj)
/-- Exact Perron-threshold equivalence and `gStar` collapse for symmetric nonnegative `W`. -/
theorem isHurwitzStable_nosBlockJacobian_iff_of_isSymm [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {dBar g a b μ : ℝ} {W : Matrix ι ι ℝ} (hW : ∀ i j, 0 ≤ W i j) (hSymm : W.IsSymm)
    (hg : 0 ≤ g) (haμ : 0 < a + μ) :
    (nosBlockJacobian (fun _ : ι ↦ dBar) (g • W) a b μ).IsHurwitzStable ↔
      g * Matrix.perronRoot W < kStar dBar a b μ :=
  isHurwitzStable_nosBlockJacobian_iff_of_real_spectrum hW hg haμ
    (fun _ heig ↦ im_eq_zero_of_isSymm_eigenvector hSymm heig)
theorem isHurwitzStable_nosBlockJacobian_iff_lt_gStar_of_isSymm [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {dBar g a b μ : ℝ} {W : Matrix ι ι ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (hSymm : W.IsSymm) (hg : 0 ≤ g) (haμ : 0 < a + μ) (hρ : 0 < Matrix.perronRoot W) :
    Matrix.perronRoot W * gStar dBar a b μ (Matrix.perronRoot W) = kStar dBar a b μ ∧
      ((nosBlockJacobian (fun _ : ι ↦ dBar) (g • W) a b μ).IsHurwitzStable ↔
        g < gStar dBar a b μ (Matrix.perronRoot W)) :=
  ⟨by rw [gStar_eq, mul_div_cancel₀ _ hρ.ne'], by
    rw [isHurwitzStable_nosBlockJacobian_iff_of_isSymm hW hSymm hg haμ, gStar_eq, lt_div_iff₀ hρ]⟩
/-- Exact Perron-threshold equivalence for `W ≥ 0` when `dBar + g * Matrix.perronRoot W ≤ 0`. -/
theorem isHurwitzStable_nosBlockJacobian_iff_of_dBar_add_nonpos [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {dBar g a b μ : ℝ} {W : Matrix ι ι ℝ} (hW : ∀ i j, 0 ≤ W i j) (hg : 0 ≤ g)
    (haμ : 0 < a + μ) (hd : dBar + g * Matrix.perronRoot W ≤ 0) :
    (nosBlockJacobian (fun _ : ι ↦ dBar) (g • W) a b μ).IsHurwitzStable ↔
      g * Matrix.perronRoot W < kStar dBar a b μ := by
  refine ⟨isHurwitzStable_nosBlockJacobian_imp_lt_kStar hW haμ, fun hk ↦ ?_⟩
  rw [isHurwitzStable_nosBlockJacobian_iff_bilharzFrank]; intro ω heig
  have hre_le : ω.re ≤ Matrix.perronRoot W :=
    (Complex.re_le_norm ω).trans (norm_le_perronRoot_of_complex_eigenvector heig)
  have hnegX : 0 ≤ -(dBar + g * ω.re) := by linarith [mul_le_mul_of_nonneg_left hre_le hg]
  obtain ⟨h1, hpos1⟩ := mode_real_bounds_of_lt_kStar haμ
    ((mul_le_mul_of_nonneg_left hre_le hg).trans_lt hk)
  have hnn2 : 0 ≤ (a + μ) * (-(dBar + g * ω.re)) * g ^ 2 * ω.im ^ 2 := by positivity
  exact ⟨h1, by linarith⟩

/-! ### Directed four-cycle counterexample for complex eigenmodes -/
/-- Directed $4$-cycle permutation matrix $C_4 \in M_4(\mathbb{R})$ with $C_4(i, i + 1) = 1$. -/
def c4Matrix : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j : Fin 4 ↦ if j = i + 1 then 1 else 0
theorem c4Matrix_eq :
    c4Matrix = Matrix.of fun i j : Fin 4 ↦ if j = i + 1 then 1 else 0 := by rfl
@[simp] theorem c4Matrix_apply (i j : Fin 4) : c4Matrix i j = if j = i + 1 then 1 else 0 := by rfl
theorem c4Matrix_nonneg (i j : Fin 4) : 0 ≤ c4Matrix i j := by
  rw [c4Matrix_apply]; split_ifs <;> norm_num
theorem c4Matrix_diag_zero (i : Fin 4) : c4Matrix i i = 0 := by fin_cases i <;> simp
theorem c4Matrix_rowSum (i : Fin 4) : ∑ j : Fin 4, c4Matrix i j = 1 := by fin_cases i <;> simp
private lemma c4Matrix_pow_apply (k : ℕ) (i j : Fin 4) :
    (c4Matrix ^ k) i j = if j = i + ⟨k % 4, Nat.mod_lt k (by decide)⟩ then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    have h0 : (⟨0 % 4, Nat.mod_lt 0 (by decide)⟩ : Fin 4) = 0 := rfl
    rw [h0, add_zero]; by_cases h : i = j <;> simp [h, eq_comm]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]; simp only [ih, c4Matrix_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (i + ⟨k % 4, Nat.mod_lt k (by decide)⟩)]
    have hstep : i + ⟨k % 4, Nat.mod_lt k (by decide)⟩ + 1 =
        i + ⟨(k + 1) % 4, Nat.mod_lt (k + 1) (by decide)⟩ := by ext; simp [Fin.val_add]; omega
    simp [hstep]
/-- Irreducibility, unit Perron root, and imaginary eigenmode `Complex.I` of `c4Matrix`. -/
theorem c4Matrix_isIrreducible : c4Matrix.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos c4Matrix_nonneg]; intro i j
  refine ⟨(j - i).val + 4, by omega, ?_⟩; rw [c4Matrix_pow_apply]
  have hmod : (⟨((j - i).val + 4) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = j - i := by ext; simp
  rw [hmod, add_sub_cancel]; simp
theorem perronRoot_c4Matrix : Matrix.perronRoot c4Matrix = 1 := by
  refine le_antisymm ?_ (Matrix.le_perronRoot_of_le_rowSum c4Matrix_nonneg zero_le_one
    (fun i ↦ (c4Matrix_rowSum i).ge))
  refine (Matrix.perronRoot_le_linftyOpNorm c4Matrix).trans_eq ?_
  rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · rw [Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (c4Matrix_nonneg i j), c4Matrix_rowSum]
  · have h0 : (∑ j : Fin 4, |c4Matrix 0 j|) = 1 := by
      rw [Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (c4Matrix_nonneg 0 j), c4Matrix_rowSum]
    exact h0 ▸ Finset.le_sup' (f := fun i : Fin 4 ↦ ∑ j : Fin 4, |c4Matrix i j|)
      (Finset.mem_univ 0)
theorem exists_eigenvector_I_c4Matrix :
    ∃ v : Fin 4 → ℂ, v ≠ 0 ∧ (c4Matrix.map (algebraMap ℝ ℂ)) *ᵥ v = Complex.I • v := by
  set v : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]
  refine ⟨v, fun h0 ↦ by simpa [v] using congrFun h0 0, funext fun i ↦ ?_⟩
  fin_cases i <;> simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
/-- Directed $4$-cycle counterexample in the admissible parameter box: `vStar = 1 / 2` is an exact
equilibrium, `0 ≤ g * Matrix.perronRoot c4Matrix < kStar dBar a b μ`, and the Perron mode is
Hurwitz stable, yet `nosBlockJacobian` is unstable at imaginary mode `ω = Complex.I`. -/
theorem c4Matrix_not_isHurwitzStable_of_lt_kStar :
    let α : ℝ := 9 / 10; let κ : ℝ := 2; let β : ℝ := 7 / 10; let lam : ℝ := 1 / 5
    let χ : ℝ := 0; let a : ℝ := 4 / 5; let b : ℝ := 101 / 80; let μ : ℝ := 1 / 5
    let γ : ℝ := 21 / 200; let vStar : ℝ := 1 / 2; let g : ℝ := 9 / 100
    let dBar : ℝ := nosDamping (fSatDeriv α κ vStar) β lam χ
    α ∈ Set.Icc (2 / 5 : ℝ) 1 ∧ (κ = 1 / 2 ∨ κ = 2) ∧ β ∈ Set.Icc (-1 / 10 : ℝ) (4 / 5) ∧
      γ ∈ Set.Icc (0 : ℝ) (3 / 20) ∧ lam ∈ Set.Icc (1 / 10 : ℝ) (3 / 10) ∧
      χ ∈ Set.Icc (0 : ℝ) (2 / 25) ∧ a ∈ Set.Icc (3 / 5 : ℝ) (9 / 5) ∧
      b ∈ Set.Icc (3 / 5 : ℝ) (8 / 5) ∧ μ ∈ Set.Icc (0 : ℝ) (7 / 20) ∧
      nosEqMap α κ (nosLinSlope β lam χ a b μ) (nosConstDrive γ χ 0 0) vStar = 0 ∧
      dBar = 9 / 10 ∧ kStar dBar a b μ = 1 / 10 ∧ 0 ≤ g ∧
      g * Matrix.perronRoot c4Matrix < kStar dBar a b μ ∧
      (nosNodeJacobian (dBar + g * Matrix.perronRoot c4Matrix) a b μ).IsHurwitzStable ∧
      ¬ (nosBlockJacobian (fun _ : Fin 4 ↦ dBar) (g • c4Matrix) a b μ).IsHurwitzStable := by
  dsimp only
  have hdBar : nosDamping (fSatDeriv (9 / 10) 2 (1 / 2)) (7 / 10) (1 / 5) 0 = 9 / 10 := by
    rw [nosDamping_eq, fSatDeriv_eq]; norm_num
  have hkStar : kStar (9 / 10) (4 / 5) (101 / 80) (1 / 5) = 1 / 10 := by rw [kStar_eq]; norm_num
  refine ⟨by norm_num, Or.inr rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, hdBar, by rw [hdBar, hkStar], by norm_num, ?_,
    ?_, ?_⟩
  · rw [nosEqMap_eq, fSat_eq, nosLinSlope_eq, nosConstDrive_eq]; norm_num
  · rw [perronRoot_c4Matrix, hdBar, hkStar]; norm_num
  · rw [hdBar, perronRoot_c4Matrix, Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two,
      Matrix.det_fin_two]
    simp only [nosNodeJacobian_zero_zero, nosNodeJacobian_zero_one, nosNodeJacobian_one_zero,
      nosNodeJacobian_one_one]; norm_num
  · rw [hdBar, isHurwitzStable_nosBlockJacobian_iff_bilharzFrank]; intro hBF
    have hI := (hBF Complex.I exists_eigenvector_I_c4Matrix).2
    simp only [Complex.I_re, Complex.I_im] at hI; norm_num at hI

/-! ### Unit Perron-eigenvector specialization and symmetric stability witness -/

/-- Rayleigh quotient specialization of `rayleigh_nosBlockJacobian_eq_nosNodeJacobian` onto the
unit Perron eigenvector `Matrix.perronVec W` of an irreducible nonnegative matrix `W`. -/
theorem rayleigh_nosBlockJacobian_perronVec [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (dVec : ι → ℝ) {W : Matrix ι ι ℝ} (hW : W.IsIrreducible) (g a b μ : ℝ) :
    (Matrix.of fun p q : Fin 2 ↦ perronModeBasis (Matrix.perronVec W) p ⬝ᵥ
      (nosBlockJacobian dVec (g • W) a b μ *ᵥ perronModeBasis (Matrix.perronVec W) q)) =
      nosNodeJacobian (perronWeightedDamping dVec (Matrix.perronVec W) +
        g * Matrix.perronRoot W) a b μ := by
  have hdot : Matrix.perronVec W ⬝ᵥ Matrix.perronVec W = 1 :=
    Matrix.perronVec_dotProduct_self hW
  have hray := rayleigh_nosBlockJacobian_eq_nosNodeJacobian dVec g a b μ
    (hdot.symm ▸ one_ne_zero) (Matrix.mulVec_perronVec hW)
  simpa [hdot] using hray

/-- Invariant-subspace specialization of `nosBlockJacobian_mulVec_sumElim_const` onto the Perron
eigenvector `Matrix.perronVec W` of an irreducible nonnegative matrix `W`. -/
theorem nosBlockJacobian_mulVec_perronVec [Fintype ι] [DecidableEq ι]
    (dBar g a b μ : ℝ) {W : Matrix ι ι ℝ} (hW : W.IsIrreducible) (c₁ c₂ : ℝ) :
    nosBlockJacobian (fun _ : ι ↦ dBar) (g • W) a b μ *ᵥ
        Sum.elim (c₁ • Matrix.perronVec W) (c₂ • Matrix.perronVec W) =
      Sum.elim (((nosNodeJacobian (dBar + g * Matrix.perronRoot W) a b μ *ᵥ ![c₁, c₂]) 0) •
          Matrix.perronVec W)
        (((nosNodeJacobian (dBar + g * Matrix.perronRoot W) a b μ *ᵥ ![c₁, c₂]) 1) •
          Matrix.perronVec W) :=
  nosBlockJacobian_mulVec_sumElim_const dBar g a b μ (Matrix.mulVec_perronVec hW) c₁ c₂

/-- Unconditional Hurwitz-stability witness on the nontrivial $2 \times 2$ symmetric irreducible
nonnegative matrix `W = ![![0, 1], ![1, 0]]` with `g > 0`, `perronRoot W = 1`, and
`g < gStar dBar a b μ (Matrix.perronRoot W)`. -/
theorem exists_symmetric_network_stability_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    let dBar : ℝ := -1; let a : ℝ := 1; let b : ℝ := 1; let μ : ℝ := 1; let g : ℝ := 1 / 2
    (∀ i j : Fin 2, 0 ≤ W i j) ∧ W.IsSymm ∧ W.IsIrreducible ∧ 0 < g ∧ 0 < a + μ ∧
      Matrix.perronRoot W = 1 ∧ g < gStar dBar a b μ (Matrix.perronRoot W) ∧
      (nosBlockJacobian (fun _ : Fin 2 ↦ dBar) (g • W) a b μ).IsHurwitzStable := by
  dsimp only
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  have hW_nn : ∀ i j : Fin 2, 0 ≤ W i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [W]
  have hW_symm : W.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  have hW_irred : W.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hW_nn]
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨2, by norm_num, by simp [W, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
    · exact ⟨1, by norm_num, by simp [W]⟩
    · exact ⟨1, by norm_num, by simp [W]⟩
    · exact ⟨2, by norm_num, by simp [W, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hW_row : ∀ i : Fin 2, ∑ j : Fin 2, W i j = 1 := fun i ↦ by
    fin_cases i <;> simp [W, Fin.sum_univ_two]
  have hρ : Matrix.perronRoot W = 1 := by
    refine le_antisymm ?_ (Matrix.le_perronRoot_of_le_rowSum hW_nn zero_le_one
      (fun i ↦ (hW_row i).ge))
    refine (Matrix.perronRoot_le_linftyOpNorm W).trans_eq ?_
    rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · rw [Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hW_nn i j), hW_row]
    · have h0 : (∑ j : Fin 2, |W 0 j|) = 1 := by
        rw [Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hW_nn 0 j), hW_row]
      exact h0 ▸ Finset.le_sup' (f := fun i : Fin 2 ↦ ∑ j : Fin 2, |W i j|)
        (Finset.mem_univ 0)
  have hgStar : (1 / 2 : ℝ) < gStar (-1) 1 1 1 (Matrix.perronRoot W) := by
    rw [hρ, gStar_eq, kStar_eq]; norm_num
  have hstab :
      (nosBlockJacobian (fun _ : Fin 2 ↦ (-1 : ℝ)) ((1 / 2 : ℝ) • W) 1 1 1).IsHurwitzStable :=
    (isHurwitzStable_nosBlockJacobian_iff_lt_gStar_of_isSymm hW_nn hW_symm (by norm_num)
      (by norm_num) (by rw [hρ]; norm_num)).2.mpr hgStar
  exact ⟨hW_nn, hW_symm, hW_irred, by norm_num, by norm_num, hρ, hgStar, hstab⟩

end Papers.arxiv_2509_23516
end

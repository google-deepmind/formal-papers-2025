module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Camaño, Ethan N. Epperly, Joel A.
   Tropp, "Successive randomized compression: A randomized algorithm for the compressed MPO-MPS
   product", arXiv:2504.06475 (v2), https://arxiv.org/abs/2504.06475, DOI:
   https://doi.org/10.22331/q-2026-03-10-2022. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06475.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Khatri–Rao Randomized QB Exact Recovery and Moment Bounds (`arXiv:2504.06475v2`)

Formalizes Theorem 2 (`thm:khatri-rao`, Appendix A) of Camaño–Epperly–Tropp (*Successive
randomized compression: A randomized algorithm for the compressed MPO-MPS product*,
`arXiv:2504.06475v2`), together with full-column-rank a.s. and Gaussian/Khatri–Rao isotropy
and fourth-moment (`MemLp`) lemmas under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_06475

open scoped BigOperators ComplexOrder ENNReal Matrix NNReal
open Matrix MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

/-! ### 1. Nonsingular Submatrix Extraction -/

section SubmatrixRank

private lemma exists_linearIndependent_cols {𝕜 m n : Type*} [Field 𝕜] [Fintype n]
    (A : Matrix m n 𝕜) {k : ℕ} (hk : k ≤ A.rank) :
    ∃ colIdx : Fin k → n, LinearIndependent 𝕜 (fun c : Fin k ↦ A.col (colIdx c)) := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols] at hk
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent 𝕜 (Set.range A.col)
  have hb_fin : b.Finite := (Set.finite_range A.col).subset hb_sub
  let : Fintype b := hb_fin.fintype
  have hcard : k ≤ Fintype.card b := by
    calc k ≤ Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range A.col)) := hk
      _ = Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range ((↑) : b → m → 𝕜))) := by
        rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_span]
      _ = Fintype.card b := finrank_span_eq_card hb_li
  let v : Fin k → b := fun c ↦ (Fintype.equivFin b).symm (Fin.castLE hcard c)
  choose colIdx hcolIdx using fun c : Fin k ↦ hb_sub (v c).2
  refine ⟨colIdx, ?_⟩
  rw [show (fun c : Fin k ↦ A.col (colIdx c)) = ((↑) : b → m → 𝕜) ∘ v from funext hcolIdx]
  exact hb_li.comp v ((Fintype.equivFin b).symm.injective.comp (Fin.castLE_injective hcard))

/-- Any matrix `A` of rank at least `k` admits injective `rowIdx : Fin k → m` and
`colIdx : Fin k → n` with `(A.submatrix rowIdx colIdx).det ≠ 0`. -/
theorem exists_submatrix_det_ne_zero {𝕜 m n : Type*} [Field 𝕜] [Fintype n]
    (A : Matrix m n 𝕜) {k : ℕ} (hk : k ≤ A.rank) :
    ∃ (rowIdx : Fin k → m) (colIdx : Fin k → n),
      Function.Injective rowIdx ∧ Function.Injective colIdx ∧
        (A.submatrix rowIdx colIdx).det ≠ 0 := by
  classical
  obtain ⟨colIdx, hcol⟩ := exists_linearIndependent_cols A hk
  have hcol_inj : Function.Injective colIdx := fun _ _ heq ↦ hcol.injective (by simp [heq])
  let B : Matrix m (Fin k) 𝕜 := A.submatrix id colIdx
  have hBcol : LinearIndependent 𝕜 B.col := by
    rw [show B.col = fun c ↦ A.col (colIdx c) from by funext c i; rfl]; exact hcol
  have hspan : Submodule.span 𝕜 (Set.range B.row) = ⊤ := by
    by_contra hne
    obtain ⟨T, hST⟩ := Submodule.exists_isCompl (Submodule.span 𝕜 (Set.range B.row))
    have hTne : T ≠ ⊥ := fun hT ↦ hne (by simpa [hT] using hST.sup_eq_top)
    obtain ⟨w, hwT, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hTne
    obtain ⟨i, hwi⟩ : ∃ i : Fin k, w i ≠ 0 := by
      by_contra hall; push Not at hall; exact hw0 (funext hall)
    let f : (Fin k → 𝕜) →ₗ[𝕜] 𝕜 :=
      (LinearMap.proj i).comp (T.subtype.comp (Submodule.projectionOnto T _ hST.symm))
    let x : Fin k → 𝕜 := fun j ↦ f (Pi.single j 1)
    have hf_eval : ∀ u : Fin k → 𝕜, f u = ∑ j : Fin k, u j * x j := fun u ↦ by
      conv_lhs => rw [pi_eq_sum_univ' u]
      simp [x, map_sum, map_smul, smul_eq_mul]
    have hx_sum : ∑ j : Fin k, x j • B.col j = 0 := by
      funext r
      have hmem : B.row r ∈ Submodule.span 𝕜 (Set.range B.row) :=
        Submodule.subset_span ⟨r, rfl⟩
      have hfr : f (B.row r) = 0 := by
        simp [f, Submodule.projectionOnto_apply_right hST.symm ⟨B.row r, hmem⟩]
      rw [hf_eval (B.row r)] at hfr
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, B, Matrix.row,
        Matrix.col] using hfr
    have hx0 : ∀ j, x j = 0 := Fintype.linearIndependent_iff.mp hBcol x hx_sum
    have hfw : f w = w i := by
      simp [f, Submodule.projectionOnto_apply_left hST.symm ⟨w, hwT⟩]
    rw [hf_eval w] at hfw
    simp [hx0] at hfw
    exact hwi hfw.symm
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent 𝕜 (Set.range B.row)
  have : Finite b := hb_li.finite
  let : Fintype b := Fintype.ofFinite b
  have hcard : k ≤ Fintype.card b := le_of_eq <| by
    calc k = Module.finrank 𝕜 (Fin k → 𝕜) := by simp
      _ = Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range B.row)) := by
        rw [hspan, finrank_top]
      _ = Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range ((↑) : b → Fin k → 𝕜))) := by
        rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_span]
      _ = Fintype.card b := finrank_span_eq_card hb_li
  let v : Fin k → b := fun r ↦ (Fintype.equivFin b).symm (Fin.castLE hcard r)
  choose rowIdx hrowIdx using fun r : Fin k ↦ hb_sub (v r).2
  have hrow : LinearIndependent 𝕜 (fun r : Fin k ↦ B.row (rowIdx r)) := by
    rw [show (fun r : Fin k ↦ B.row (rowIdx r)) = ((↑) : b → Fin k → 𝕜) ∘ v from funext hrowIdx]
    exact hb_li.comp v ((Fintype.equivFin b).symm.injective.comp (Fin.castLE_injective hcard))
  have hrow_inj : Function.Injective rowIdx := fun _ _ heq ↦ hrow.injective (by simp [heq])
  let M : Matrix (Fin k) (Fin k) 𝕜 := A.submatrix rowIdx colIdx
  have hMrow : LinearIndependent 𝕜 M.row := by
    rw [show M.row = fun r ↦ B.row (rowIdx r) from by funext r c; rfl]; exact hrow
  choose invCol hinvCol using fun j : Fin k ↦ hMrow.mulVec_surjective (Pi.single j (1 : 𝕜))
  let N : Matrix (Fin k) (Fin k) 𝕜 := Matrix.of fun i j ↦ invCol j i
  have hMN : M * N = 1 := by
    ext i j; simpa [N, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
      Pi.single_apply, eq_comm] using congrFun (hinvCol j) i
  have hdet : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
  refine ⟨rowIdx, colIdx, hrow_inj, hcol_inj, fun hzero ↦ ?_⟩
  rw [hzero, zero_mul] at hdet; exact zero_ne_one hdet

private lemma rank_ge_of_submatrix_det_ne_zero {m n : Type*} [Fintype n] {k : ℕ}
    {A : Matrix m n ℂ} {rowIdx : Fin k → m} {colIdx : Fin k → n}
    (hdet : (A.submatrix rowIdx colIdx).det ≠ 0) : k ≤ A.rank := by
  have hli : LinearIndependent ℂ (A.submatrix rowIdx colIdx)ᵀ.row := by
    rw [Matrix.row_transpose]; exact Matrix.linearIndependent_cols_of_det_ne_zero hdet
  have hrank : (A.submatrix rowIdx colIdx).rank = k := by
    rw [← Matrix.rank_transpose]; simpa using hli.rank_matrix
  exact hrank ▸ Matrix.rank_submatrix_le A rowIdx colIdx

end SubmatrixRank

/-! ### 2. Multivariate Polynomial Non-Vanishing and Full-Column-Rank Almost Surely -/

section PolynomialZeroLocus

private def khatriRaoVarMat (n : ℕ) (d : Fin n → ℕ) (k : ℕ) :
    Matrix ((j : Fin n) → Fin (d j)) (Fin k)
      (MvPolynomial ((j : Fin n) × Fin (d j) × Fin k) ℂ) :=
  Matrix.piKhatriRao fun j ↦ Matrix.of fun (s : Fin (d j)) (c : Fin k) ↦
    MvPolynomial.X ⟨j, s, c⟩

private def khatriRaoMinorPoly {M n k : ℕ} {d : Fin n → ℕ}
    (A : Matrix (Fin M) ((j : Fin n) → Fin (d j)) ℂ) (rowIdx : Fin k → Fin M) :
    MvPolynomial ((j : Fin n) × Fin (d j) × Fin k) ℂ :=
  ((A.map MvPolynomial.C * khatriRaoVarMat n d k).submatrix rowIdx id).det

private lemma eval_khatriRaoMinorPoly {M n k : ℕ} {d : Fin n → ℕ}
    (A : Matrix (Fin M) ((j : Fin n) → Fin (d j)) ℂ) (rowIdx : Fin k → Fin M)
    (x : ((j : Fin n) × Fin (d j) × Fin k) → ℂ) :
    MvPolynomial.eval x (khatriRaoMinorPoly A rowIdx) =
      ((A * Matrix.piKhatriRao fun j ↦ Matrix.of fun s c ↦ x ⟨j, s, c⟩).submatrix
        rowIdx id).det := by
  classical
  change (MvPolynomial.eval x : MvPolynomial _ ℂ →+* ℂ)
    (((A.map MvPolynomial.C * khatriRaoVarMat n d k).submatrix rowIdx id).det) = _
  rw [RingHom.map_det_submatrix]; congr 1; ext r c
  simp only [Matrix.submatrix_apply, Matrix.map_apply, id_eq, Matrix.mul_apply, map_sum,
    map_mul, MvPolynomial.eval_C, khatriRaoVarMat, Matrix.piKhatriRao_apply, Matrix.of_apply,
    map_prod, MvPolynomial.eval_X]

private lemma khatriRaoMinorPoly_eval_basis_witness {M n k : ℕ} {d : Fin n → ℕ}
    (A : Matrix (Fin M) ((j : Fin n) → Fin (d j)) ℂ)
    (rowIdx : Fin k → Fin M) (colIdx : Fin k → ((j : Fin n) → Fin (d j))) :
    MvPolynomial.eval (fun q : (j : Fin n) × Fin (d j) × Fin k ↦
        ((if q.2.1 = colIdx q.2.2 q.1 then (1 : ℝ) else 0 : ℝ) : ℂ))
      (khatriRaoMinorPoly A rowIdx) = (A.submatrix rowIdx colIdx).det := by
  classical
  rw [eval_khatriRaoMinorPoly]; congr 1; ext r c
  have hkr : ∀ idx : (j : Fin n) → Fin (d j),
      Matrix.piKhatriRao (fun j ↦ Matrix.of fun s c' ↦
        ((if s = colIdx c' j then (1 : ℝ) else 0 : ℝ) : ℂ)) idx c =
        if idx = colIdx c then (1 : ℂ) else 0 := fun idx ↦ by
    rw [Matrix.piKhatriRao_apply]
    by_cases h : idx = colIdx c
    · subst h; simp
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, hkr, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma khatriRaoMinorPoly_ne_zero {M n k : ℕ} {d : Fin n → ℕ}
    (A : Matrix (Fin M) ((j : Fin n) → Fin (d j)) ℂ)
    {rowIdx : Fin k → Fin M} {colIdx : Fin k → ((j : Fin n) → Fin (d j))}
    (hdet : (A.submatrix rowIdx colIdx).det ≠ 0) : khatriRaoMinorPoly A rowIdx ≠ 0 := by
  intro hzero
  have hev := khatriRaoMinorPoly_eval_basis_witness A rowIdx colIdx
  rw [hzero, map_zero] at hev; exact hdet hev.symm

private def partPoly {σ : Type*} (f : ℂ → ℝ) (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (f (P.coeff m))

private lemma eval_ofReal_eq_re_add_I_mul_im {σ : Type*} (P : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval (fun q ↦ (x q : ℂ)) P =
      (MvPolynomial.eval x (partPoly Complex.re P) : ℂ) +
        Complex.I * (MvPolynomial.eval x (partPoly Complex.im P) : ℂ) := by
  have hmono : ∀ m : σ →₀ ℕ, ∀ c : ℂ,
      MvPolynomial.eval (fun q ↦ (x q : ℂ)) (MvPolynomial.monomial m c) =
        (MvPolynomial.eval x (MvPolynomial.monomial m c.re) : ℂ) +
          Complex.I * (MvPolynomial.eval x (MvPolynomial.monomial m c.im) : ℂ) := fun m c ↦ by
    have hp : (m.prod fun n e ↦ (x n : ℂ) ^ e) = ((m.prod fun n e ↦ x n ^ e : ℝ) : ℂ) := by
      simp [Finsupp.prod, Complex.ofReal_prod, Complex.ofReal_pow]
    simp only [MvPolynomial.eval_monomial, Complex.ofReal_mul, hp]
    conv_lhs => arg 1; rw [← Complex.re_add_im c]
    ring
  conv_lhs => rw [P.as_sum]
  simp only [map_sum, partPoly, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ hmono m (P.coeff m)

private lemma realPartPoly_or_imagPartPoly_ne_zero {M n k : ℕ} {d : Fin n → ℕ}
    (A : Matrix (Fin M) ((j : Fin n) → Fin (d j)) ℂ)
    {rowIdx : Fin k → Fin M} {colIdx : Fin k → ((j : Fin n) → Fin (d j))}
    (hdet : (A.submatrix rowIdx colIdx).det ≠ 0) :
    partPoly Complex.re (khatriRaoMinorPoly A rowIdx) ≠ 0 ∨
      partPoly Complex.im (khatriRaoMinorPoly A rowIdx) ≠ 0 := by
  let P := khatriRaoMinorPoly A rowIdx
  let xw : ((j : Fin n) × Fin (d j) × Fin k) → ℝ :=
    fun q ↦ if q.2.1 = colIdx q.2.2 q.1 then 1 else 0
  have hev : MvPolynomial.eval (fun q ↦ (xw q : ℂ)) P ≠ 0 :=
    (khatriRaoMinorPoly_eval_basis_witness A rowIdx colIdx) ▸ hdet
  rw [eval_ofReal_eq_re_add_I_mul_im] at hev
  by_contra hboth; rw [not_or, not_ne_iff, not_ne_iff] at hboth
  simp [P, hboth.1, hboth.2] at hev

private def extractEntry {n p k : ℕ} {d : Fin n → ℕ} {α : Type*} (hkp : k ≤ p)
    (Ω : (j : Fin n) → Matrix (Fin (d j)) (Fin p) α) :
    ((j : Fin n) × Fin (d j) × Fin k) → α :=
  fun q ↦ Ω q.1 q.2.1 (Fin.castLE hkp q.2.2)

@[fun_prop]
private lemma measurable_extractEntry {n p k : ℕ} {d : Fin n → ℕ} {α : Type*}
    [MeasurableSpace α] (hkp : k ≤ p) : Measurable (extractEntry (d := d) (α := α) hkp) :=
  measurable_pi_iff.mpr fun q ↦ Matrix.measurable_apply.comp (measurable_pi_apply q.1)

private lemma measurePreserving_extractEntry {n p k : ℕ} {d : Fin n → ℕ} {α : Type*}
    [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    {M : (j : Fin n) → Measure (Matrix (Fin (d j)) (Fin p) α)}
    (hM : ∀ j, MeasurePreserving (fun (G : Matrix (Fin (d j)) (Fin p) α)
        (q : Fin (d j) × Fin p) ↦ G q.1 q.2) (M j) (Measure.pi fun _ : Fin (d j) × Fin p ↦ ν))
    (hkp : k ≤ p) :
    MeasurePreserving (extractEntry (d := d) (α := α) hkp) (Measure.pi M)
      (Measure.pi fun _ : (j : Fin n) × Fin (d j) × Fin k ↦ ν) := by
  have h1 := measurePreserving_pi M (fun j ↦ Measure.pi fun _ : Fin (d j) × Fin p ↦ ν) hM
  have h2 := MeasurePreserving.symm
    (MeasurableEquiv.piCurry (fun (j : Fin n) (_ : Fin (d j) × Fin p) ↦ α))
    (TauCeti.measurePreserving_piCurry (fun (j : Fin n) (_ : Fin (d j) × Fin p) ↦ ν))
  let emb : ((j : Fin n) × Fin (d j) × Fin k) ↪ ((j : Fin n) × (Fin (d j) × Fin p)) :=
    { toFun := fun q ↦ ⟨q.1, (q.2.1, Fin.castLE hkp q.2.2)⟩
      inj' := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
        rcases Sigma.mk.inj_iff.mp h with ⟨rfl, h⟩
        simp only [heq_eq_eq, Prod.mk.injEq] at h
        cases h.1; cases Fin.castLE_injective hkp h.2; rfl }
  exact ((TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : (j : Fin n) × (Fin (d j) × Fin p) ↦ ν) emb).comp h2).comp h1

private noncomputable def stdComplexScalarMeasure : Measure ℂ :=
  (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun z : Fin 1 → ℂ ↦ z 0)

private instance isProbabilityMeasure_stdComplexScalarMeasure :
    IsProbabilityMeasure stdComplexScalarMeasure :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).mpr inferInstance

private instance nullSingletonClass_stdComplexScalarMeasure :
    NullSingletonClass stdComplexScalarMeasure := by
  refine ⟨fun c ↦ ?_⟩
  have hsub : ({c} : Set ℂ) ⊆ Complex.re ⁻¹' {c.re} := fun z hz ↦ by
    simp only [Set.mem_singleton_iff] at hz; simp [hz]
  have hre : stdComplexScalarMeasure.map Complex.re =
      gaussianReal 0 (((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re / 2).toNNReal := by
    have hfst := congrArg Measure.fst (map_re_im_sub_eval_properComplexGaussianMeasure
      (0 : Fin 1 → ℂ) Matrix.PosSemidef.one 0)
    rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop), Measure.fst_prod] at hfst
    rw [stdComplexScalarMeasure, Measure.map_map Complex.continuous_re.measurable
      (measurable_pi_apply 0)]
    simpa [Function.comp_def] using hfst
  have hvne : (((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re / 2).toNNReal ≠ 0 := by
    simp [Real.toNNReal_eq_zero]
  have hnull : (stdComplexScalarMeasure.map Complex.re) {c.re} = 0 := by
    rw [hre]; exact @measure_singleton _ _ _ (nullSingletonClass_gaussianReal hvne) c.re
  rw [Measure.map_apply Complex.continuous_re.measurable (measurableSet_singleton c.re)] at hnull
  exact measure_mono_null hsub hnull

private lemma properComplexGaussianMeasure_one_eq_pi (M : ℕ) :
    properComplexGaussianMeasure (0 : Fin M → ℂ) 1 =
      Measure.pi fun _ : Fin M ↦ stdComplexScalarMeasure := by
  have hrows : MeasurePreserving (fun (X : Matrix (Fin M) (Fin 1) ℂ) (r : Fin M) ↦ star (X r))
      (stdComplexGaussianMatrix M 1)
      (Measure.pi fun _ : Fin M ↦ properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) := by
    refine ⟨measurable_pi_iff.mpr fun r ↦ continuous_star.measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply), ?_⟩
    rw [stdComplexGaussianMatrix_def, map_star_rows_complexGaussianMatrix]
    congr 1; funext r; congr 1; ext c; simp
  have hproj : MeasurePreserving (fun (f : Fin M → Fin 1 → ℂ) (r : Fin M) ↦ f r 0)
      (Measure.pi fun _ : Fin M ↦ properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1)
      (Measure.pi fun _ : Fin M ↦ stdComplexScalarMeasure) :=
    measurePreserving_pi _ _ fun _ ↦ ⟨measurable_pi_apply 0, rfl⟩
  have hvec_eq : (fun X : Matrix (Fin M) (Fin 1) ℂ ↦ (Xᴴ).vec) =
      fun X (p : Fin M × Fin 1) ↦ star (X p.1 p.2) := by funext X p; simp
  have hvec : MeasurePreserving (fun (X : Matrix (Fin M) (Fin 1) ℂ) ↦ (Xᴴ).vec)
      (stdComplexGaussianMatrix M 1) (properComplexGaussianMeasure (0 : Fin M × Fin 1 → ℂ) 1) :=
    ⟨hvec_eq ▸
        measurable_pi_iff.mpr fun _ ↦ continuous_star.measurable.comp Matrix.measurable_apply,
      map_vec_conjTranspose_stdComplexGaussianMatrix M 1⟩
  have hcomp : MeasurePreserving (fun (z : Fin M × Fin 1 → ℂ) (r : Fin M) ↦ z (r, 0))
      (properComplexGaussianMeasure (0 : Fin M × Fin 1 → ℂ) 1)
      (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) := by
    refine ⟨measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (r, 0), ?_⟩
    have hm := map_comp_properComplexGaussianMeasure (0 : Fin M × Fin 1 → ℂ)
      Matrix.PosSemidef.one (fun r : Fin M ↦ (r, (0 : Fin 1)))
    have hsub : (1 : Matrix (Fin M × Fin 1) (Fin M × Fin 1) ℂ).submatrix
        (fun r : Fin M ↦ (r, 0)) (fun r : Fin M ↦ (r, 0)) = 1 := by
      ext r s; simp [Matrix.one_apply]
    have h0 : ((0 : Fin M × Fin 1 → ℂ) ∘ fun r : Fin M ↦ (r, (0 : Fin 1))) = 0 := rfl
    rw [hsub, h0] at hm; exact hm
  have heq : (fun (f : Fin M → Fin 1 → ℂ) (r : Fin M) ↦ f r 0) ∘
      (fun (X : Matrix (Fin M) (Fin 1) ℂ) (r : Fin M) ↦ star (X r)) =
      (fun (z : Fin M × Fin 1 → ℂ) (r : Fin M) ↦ z (r, 0)) ∘
      (fun (X : Matrix (Fin M) (Fin 1) ℂ) ↦ (Xᴴ).vec) := by funext X r; simp
  rw [← (hcomp.comp hvec).map_eq, ← (hproj.comp hrows).map_eq, heq]

private lemma measurePreserving_entry_stdComplexGaussianMatrix (M K : ℕ) :
    MeasurePreserving (fun (X : Matrix (Fin M) (Fin K) ℂ) (q : Fin M × Fin K) ↦ X q.1 q.2)
      (stdComplexGaussianMatrix M K)
      (Measure.pi fun _ : Fin M × Fin K ↦ stdComplexScalarMeasure) := by
  have hind := iIndepFun_row_complexGaussianMatrix M K 0 1
  rw [← stdComplexGaussianMatrix_def] at hind
  have hmeas_row : ∀ r : Fin M, Measurable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ X r) :=
    fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  have hrows : MeasurePreserving (fun (X : Matrix (Fin M) (Fin K) ℂ) (r : Fin M) ↦ X r)
      (stdComplexGaussianMatrix M K)
      (Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin K ↦ stdComplexScalarMeasure) := by
    refine ⟨measurable_pi_iff.mpr hmeas_row, ?_⟩
    rw [hind.map_fun_eq_pi_map (fun r ↦ (hmeas_row r).aemeasurable)]
    congr 1; funext r
    rw [map_row_stdComplexGaussianMatrix M K r, properComplexGaussianMeasure_one_eq_pi K]
  have hcur := MeasurePreserving.symm
    (MeasurableEquiv.piCurry (fun (_ : Fin M) (_ : Fin K) ↦ ℂ))
    (TauCeti.measurePreserving_piCurry (fun (_ : Fin M) (_ : Fin K) ↦ stdComplexScalarMeasure))
  let emb : (Fin M × Fin K) ↪ ((_ : Fin M) × Fin K) :=
    { toFun := fun q ↦ ⟨q.1, q.2⟩, inj' := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl }
  exact ((TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : (_ : Fin M) × Fin K ↦ stdComplexScalarMeasure) emb).comp hcur).comp hrows

/-- Full-column-rank lower bound a.s. for a real Khatri–Rao Gaussian test matrix. -/
theorem ae_rank_mul_piKhatriRao_ge_real {M n p k : ℕ} {d : Fin n → ℕ}
    (A : Matrix (Fin M) ((j : Fin n) → Fin (d j)) ℂ) (hk : k ≤ A.rank) (hkp : k ≤ p) :
    ∀ᵐ Ω ∂khatriRaoRealGaussianLaw d p,
      k ≤ (A * Matrix.piKhatriRao (fun j ↦ (Ω j).map Complex.ofReal)).rank := by
  obtain ⟨rowIdx, _, _, _, hdet⟩ := exists_submatrix_det_ne_zero A hk
  let P := khatriRaoMinorPoly A rowIdx
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hsub_eval : ∀ Ω : (j : Fin n) → Matrix (Fin (d j)) (Fin p) ℝ,
      ¬ k ≤ (A * Matrix.piKhatriRao (fun j ↦ (Ω j).map Complex.ofReal)).rank →
      MvPolynomial.eval (fun q ↦ (extractEntry (α := ℝ) hkp Ω q : ℂ)) P = 0 := fun Ω hnot ↦ by
    have hdet0 : ((A * Matrix.piKhatriRao (fun j ↦ (Ω j).map Complex.ofReal)).submatrix
        rowIdx (Fin.castLE hkp)).det = 0 := by
      by_contra hne; exact hnot (rank_ge_of_submatrix_det_ne_zero hne)
    rw [← hdet0]
    exact eval_khatriRaoMinorPoly A rowIdx (fun q ↦ (extractEntry (α := ℝ) hkp Ω q : ℂ))
  have hnull_real : ∃ Q : MvPolynomial ((j : Fin n) × Fin (d j) × Fin k) ℝ, Q ≠ 0 ∧
      {Ω : (j : Fin n) → Matrix (Fin (d j)) (Fin p) ℝ |
        ¬ k ≤ (A * Matrix.piKhatriRao (fun j ↦ (Ω j).map Complex.ofReal)).rank} ⊆
        extractEntry hkp ⁻¹' {x | MvPolynomial.eval x Q = 0} := by
    rcases realPartPoly_or_imagPartPoly_ne_zero A hdet with hre | him
    · refine ⟨partPoly Complex.re P, hre, fun Ω hnot ↦ ?_⟩
      have hev := hsub_eval Ω hnot
      rw [eval_ofReal_eq_re_add_I_mul_im] at hev; simpa using congrArg Complex.re hev
    · refine ⟨partPoly Complex.im P, him, fun Ω hnot ↦ ?_⟩
      have hev := hsub_eval Ω hnot
      rw [eval_ofReal_eq_re_add_I_mul_im] at hev; simpa using congrArg Complex.im hev
  rcases hnull_real with ⟨Q, hQ, hsub⟩
  rw [ae_iff]; refine measure_mono_null hsub ?_
  have hmp := measurePreserving_extractEntry (gaussianReal 0 1)
    (fun j ↦ measurePreserving_entry_stdGaussianMatrix (d j) p) hkp
  rw [khatriRaoRealGaussianLaw_def, ← Measure.map_apply (measurable_extractEntry hkp)
    (MvPolynomial.measurableSet_setOfPred_eval_eq_zero Q), hmp.map_eq]
  exact MvPolynomial.measure_pi_setOfPred_eval_eq_zero (fun _ ↦ gaussianReal 0 1) Q hQ

/-- Full-column-rank lower bound a.s. for a complex Khatri–Rao Gaussian test matrix. -/
theorem ae_rank_mul_piKhatriRao_ge_complex {M n p k : ℕ} {d : Fin n → ℕ}
    (A : Matrix (Fin M) ((j : Fin n) → Fin (d j)) ℂ) (hk : k ≤ A.rank) (hkp : k ≤ p) :
    ∀ᵐ Ω ∂khatriRaoComplexGaussianLaw d p, k ≤ (A * Matrix.piKhatriRao Ω).rank := by
  obtain ⟨rowIdx, _, _, _, hdet⟩ := exists_submatrix_det_ne_zero A hk
  let P := khatriRaoMinorPoly A rowIdx
  have hsub : {Ω : (j : Fin n) → Matrix (Fin (d j)) (Fin p) ℂ |
      ¬ k ≤ (A * Matrix.piKhatriRao Ω).rank} ⊆
      extractEntry hkp ⁻¹' {x | MvPolynomial.eval x P = 0} := fun Ω hnot ↦ by
    have hdet0 : ((A * Matrix.piKhatriRao Ω).submatrix rowIdx (Fin.castLE hkp)).det = 0 := by
      by_contra hne; exact hnot (rank_ge_of_submatrix_det_ne_zero hne)
    change MvPolynomial.eval (extractEntry hkp Ω) P = 0
    rw [eval_khatriRaoMinorPoly]; exact hdet0
  rw [ae_iff]; refine measure_mono_null hsub ?_
  have hmp := measurePreserving_extractEntry stdComplexScalarMeasure
    (fun j ↦ measurePreserving_entry_stdComplexGaussianMatrix (d j) p) hkp
  rw [khatriRaoComplexGaussianLaw_def, ← Measure.map_apply (measurable_extractEntry hkp)
    (MvPolynomial.measurableSet_setOfPred_eval_eq_zero P), hmp.map_eq]
  exact MvPolynomial.measure_pi_setOfPred_eval_eq_zero _ P (khatriRaoMinorPoly_ne_zero A hdet)

/-- Full-column-rank a.s. for real Khatri–Rao Gaussian sketching (`p ≤ A.rank`). -/
theorem ae_rank_mul_piKhatriRao_eq_real {M n p : ℕ} {d : Fin n → ℕ}
    (A : Matrix (Fin M) ((j : Fin n) → Fin (d j)) ℂ) (hp : p ≤ A.rank) :
    ∀ᵐ Ω ∂khatriRaoRealGaussianLaw d p,
      (A * Matrix.piKhatriRao (fun j ↦ (Ω j).map Complex.ofReal)).rank = p := by
  filter_upwards [ae_rank_mul_piKhatriRao_ge_real A hp le_rfl] with Ω hge
  exact le_antisymm
    (by simpa using (A * Matrix.piKhatriRao (fun j ↦ (Ω j).map Complex.ofReal)).rank_le_card_width)
    hge

/-- Full-column-rank a.s. for complex Khatri–Rao Gaussian sketching (`p ≤ A.rank`). -/
theorem ae_rank_mul_piKhatriRao_eq_complex {M n p : ℕ} {d : Fin n → ℕ}
    (A : Matrix (Fin M) ((j : Fin n) → Fin (d j)) ℂ) (hp : p ≤ A.rank) :
    ∀ᵐ Ω ∂khatriRaoComplexGaussianLaw d p, (A * Matrix.piKhatriRao Ω).rank = p := by
  filter_upwards [ae_rank_mul_piKhatriRao_ge_complex A hp le_rfl] with Ω hge
  exact le_antisymm (by simpa using (A * Matrix.piKhatriRao Ω).rank_le_card_width) hge

/-- **Theorem 2 (`thm:khatri-rao`), real Gaussian case**: exact randomized QB recovery a.s. -/
theorem khatriRaoQB_exact_real {M n p : ℕ} {d : Fin n → ℕ}
    (A : Matrix (Fin M) ((j : Fin n) → Fin (d j)) ℂ) (hp : A.rank ≤ p) :
    ∀ᵐ Ω ∂khatriRaoRealGaussianLaw d p,
      randomizedQB A (Matrix.piKhatriRao (fun j ↦ (Ω j).map Complex.ofReal)) = A := by
  filter_upwards [ae_rank_mul_piKhatriRao_ge_real A le_rfl hp] with Ω hge
  rw [randomizedQB_eq_self_iff_rank_eq]; exact le_antisymm (Matrix.rank_mul_le_left A _) hge

/-- **Theorem 2 (`thm:khatri-rao`), complex Gaussian case**: exact randomized QB recovery a.s. -/
theorem khatriRaoQB_exact_complex {M n p : ℕ} {d : Fin n → ℕ}
    (A : Matrix (Fin M) ((j : Fin n) → Fin (d j)) ℂ) (hp : A.rank ≤ p) :
    ∀ᵐ Ω ∂khatriRaoComplexGaussianLaw d p, randomizedQB A (Matrix.piKhatriRao Ω) = A := by
  filter_upwards [ae_rank_mul_piKhatriRao_ge_complex A le_rfl hp] with Ω hge
  rw [randomizedQB_eq_self_iff_rank_eq]; exact le_antisymm (Matrix.rank_mul_le_left A _) hge

/-- Uniform-dimension specialization of `khatriRaoQB_exact_real` for `Fin n → Fin d`. -/
theorem khatriRaoQB_exact_real_uniform {M n d p : ℕ}
    (A : Matrix (Fin M) (Fin n → Fin d) ℂ) (hp : A.rank ≤ p) :
    ∀ᵐ Ω ∂khatriRaoRealGaussianLaw (fun _ : Fin n ↦ d) p,
      randomizedQB A (Matrix.piKhatriRao (fun j ↦ (Ω j).map Complex.ofReal)) = A :=
  khatriRaoQB_exact_real A hp

/-- Uniform-dimension specialization of `khatriRaoQB_exact_complex` for `Fin n → Fin d`. -/
theorem khatriRaoQB_exact_complex_uniform {M n d p : ℕ}
    (A : Matrix (Fin M) (Fin n → Fin d) ℂ) (hp : A.rank ≤ p) :
    ∀ᵐ Ω ∂khatriRaoComplexGaussianLaw (fun _ : Fin n ↦ d) p,
      randomizedQB A (Matrix.piKhatriRao Ω) = A :=
  khatriRaoQB_exact_complex A hp

end PolynomialZeroLocus

/-! ### 3. Isotropy and Fourth-Moment (`MemLp`) Lemmas -/

section IsotropyAndMoments

private lemma memLp_finset_sum_fun {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_comp_measurePreserving {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [NormedAddCommGroup E]
    {f : α → β} (hf : MeasurePreserving f μ ν) {g : β → E} {p : ℝ≥0∞}
    (hg : MemLp g p ν) : MemLp (fun x ↦ g (f x)) p μ :=
  (memLp_map_measure_iff (hf.map_eq.symm ▸ hg.aestronglyMeasurable)
    hf.measurable.aemeasurable).mp (hf.map_eq.symm ▸ hg)

/-- If every coordinate of `v : Fin N → ℂ` is in `L⁴(μ)`, then `∑ i, ‖(A *ᵥ v) i‖ ^ 2 ∈ L²(μ)`. -/
theorem memLp_sum_norm_sq_mulVec_of_memLp_four {M N : ℕ} {μ : Measure (Fin N → ℂ)}
    (A : Matrix (Fin M) (Fin N) ℂ) (h4 : ∀ a : Fin N, MemLp (fun v : Fin N → ℂ ↦ v a) 4 μ) :
    MemLp (fun v : Fin N → ℂ ↦ ∑ i : Fin M, ‖(A *ᵥ v) i‖ ^ 2) 2 μ := by
  refine memLp_finset_sum_fun Finset.univ _ fun i _ ↦ ?_
  have hi4 : MemLp (fun v : Fin N → ℂ ↦ (A *ᵥ v) i) 4 μ := by
    rw [show (fun v : Fin N → ℂ ↦ (A *ᵥ v) i) = fun v ↦ ∑ a : Fin N, A i a * v a from
      funext fun v ↦ by simp [Matrix.mulVec, dotProduct]]
    exact memLp_finset_sum_fun Finset.univ (fun a (v : Fin N → ℂ) ↦ A i a * v a) fun a _ ↦
      (h4 a).const_mul (A i a)
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  simpa [sq] using hi4.norm.fun_mul hi4.norm

private lemma memLp_prod_of_iIndepFun {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : Fin n → Ω → ℂ) (hX : iIndepFun X μ) (hmeas : ∀ j, Measurable (X j))
    {p : ℝ≥0} (hp0 : p ≠ 0) (hp : ∀ j, MemLp (X j) (p : ℝ≥0∞) μ) :
    MemLp (fun ω ↦ ∏ j : Fin n, X j ω) (p : ℝ≥0∞) μ := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hae : AEStronglyMeasurable (fun ω ↦ ∏ j : Fin n, X j ω) μ :=
    (Finset.measurable_prod Finset.univ fun j _ ↦ hmeas j).aestronglyMeasurable
  have hp_pos : (0 : ℝ) < p := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hp0)
  have hp_ne0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp0
  rw [memLp_iff, eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.coe_ne_top hae, eLpNorm'_eq_lintegral_eNorm,
    ENNReal.coe_toReal]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  let Y : Fin n → Ω → ℝ≥0∞ := fun j ω ↦ ‖X j ω‖ₑ ^ (p : ℝ)
  have hY : iIndepFun Y μ :=
    hX.comp (fun _ z ↦ ‖z‖ₑ ^ (p : ℝ)) fun _ ↦ measurable_eNorm.pow_const _
  have hprod_enorm : (fun ω ↦ ‖∏ j : Fin n, X j ω‖ₑ ^ (p : ℝ)) = fun ω ↦ ∏ j : Fin n, Y j ω :=
    funext fun ω ↦ by
      calc ‖∏ j : Fin n, X j ω‖ₑ ^ (p : ℝ)
          = (↑(∏ j : Fin n, ‖X j ω‖₊) : ℝ≥0∞) ^ (p : ℝ) := by rw [eNorm_eq_nnNorm, nnNorm_prod]
        _ = (∏ j : Fin n, ‖X j ω‖ₑ) ^ (p : ℝ) := by push_cast; rfl
        _ = ∏ j : Fin n, Y j ω := (ENNReal.prod_rpow_of_nonneg (by positivity)).symm
  rw [hprod_enorm, lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ Y hY
    fun j ↦ (measurable_eNorm.comp (hmeas j)).pow_const _]
  refine (ENNReal.prod_lt_top fun j _ ↦ ?_).ne
  have hlt : eLpNorm (X j) (p : ℝ≥0∞) μ ^ (p : ℝ) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg hp_pos.le (hp j).ne
  rwa [eLpNorm_nnreal_pow_eq_lintegral hp0 (hmeas j).aestronglyMeasurable] at hlt

/-- Every coordinate of the standard real Gaussian vector belongs to `Lᵖ` for finite `p`. -/
theorem memLp_coord_stdRealGaussianVec (N : ℕ) (a : Fin N) (p : ℝ≥0) :
    MemLp (fun v : Fin N → ℂ ↦ v a) (p : ℝ≥0∞)
      ((Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).map (fun x i ↦ (x i : ℂ))) := by
  have hmeas : Measurable (fun x : Fin N → ℝ ↦ fun i ↦ (x i : ℂ)) :=
    measurable_pi_iff.mpr fun i ↦ Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i)
  rw [memLp_map_measure_iff (measurable_pi_apply a).aestronglyMeasurable hmeas.aemeasurable]
  exact Complex.ofRealCLM.comp_memLp' (memLp_comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) a) (memLp_id_gaussianReal p))

/-- Standard real Gaussian random vectors in `Fin N → ℂ` satisfy `IsIsotropicColLaw`. -/
theorem isIsotropicColLaw_stdRealGaussianVec (N : ℕ) :
    IsIsotropicColLaw
      ((Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).map (fun x i ↦ (x i : ℂ))) := by
  have hmeas : Measurable (fun x : Fin N → ℝ ↦ fun i ↦ (x i : ℂ)) :=
    measurable_pi_iff.mpr fun i ↦ Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i)
  rw [isIsotropicColLaw_def]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance,
    fun a ↦ memLp_coord_stdRealGaussianVec N a 2, fun a b ↦ ?_⟩
  have hcont : Continuous (fun ω : Fin N → ℂ ↦ ω a * star (ω b)) := by fun_prop
  rw [integral_map hmeas.aemeasurable hcont.aestronglyMeasurable]
  rw [show (fun x : Fin N → ℝ ↦ (x a : ℂ) * star (x b : ℂ)) =
      fun x ↦ Complex.ofRealCLM (x a * x b) from funext fun x ↦ by simp [Complex.conj_ofReal]]
  let μ₀ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  have hmp2 : ∀ c : Fin N, MemLp (fun x : Fin N → ℝ ↦ x c) 2 μ₀ := fun c ↦
    memLp_comp_measurePreserving (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) c)
      (by simpa using memLp_id_gaussianReal 2)
  have hint_c : ∫ x : Fin N → ℝ, Complex.ofRealCLM (x a * x b) ∂μ₀ =
      Complex.ofRealCLM (∫ x : Fin N → ℝ, x a * x b ∂μ₀) := by
    change ∫ x : Fin N → ℝ,
        Complex.ofRealCLM (((fun x : Fin N → ℝ ↦ x a) * fun x : Fin N → ℝ ↦ x b) x) ∂μ₀ = _
    exact Complex.ofRealCLM.integral_comp_comm ((hmp2 a).integrable_mul (hmp2 b))
  rw [hint_c]
  by_cases hab : a = b
  · subst hab
    have heq := (integral_map (μ := μ₀) (measurable_pi_apply a).aemeasurable
      (continuous_id.mul continuous_id).aestronglyMeasurable).symm
    rw [(measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) a).map_eq] at heq
    have hsq : ∫ x : Fin N → ℝ, x a * x a ∂μ₀ = ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 := by
      simpa [sq] using heq
    rw [hsq, integral_sq_gaussianReal 0 1]; simp
  · have hmul := ((iIndepFun_pi (μ := fun _ : Fin N ↦ gaussianReal 0 1)
      (X := fun (_ : Fin N) (t : ℝ) ↦ t)
      (fun _ ↦ aemeasurable_id)).indepFun hab).integral_fun_mul_eq_mul_integral
      (measurable_pi_apply a).aestronglyMeasurable (measurable_pi_apply b).aestronglyMeasurable
    have hint0 : ∫ x : Fin N → ℝ, x a ∂μ₀ = 0 := by
      have heq := (integral_map (μ := μ₀) (measurable_pi_apply a).aemeasurable
        aestronglyMeasurable_id).symm
      rw [(measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) a).map_eq] at heq
      simpa using heq
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    change Complex.ofRealCLM _ = 0
    rw [hmul, hint0, zero_mul, map_zero]

/-- Fourth-moment (`MemLp ... 2`) bound for `∑ i, ‖(A *ᵥ v) i‖ ^ 2` under a real Gaussian
vector law. -/
theorem memLp_sum_norm_sq_mulVec_stdRealGaussianVec {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) :
    MemLp (fun v : Fin N → ℂ ↦ ∑ i : Fin M, ‖(A *ᵥ v) i‖ ^ 2) 2
      ((Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).map (fun x i ↦ (x i : ℂ))) :=
  memLp_sum_norm_sq_mulVec_of_memLp_four A fun a ↦ memLp_coord_stdRealGaussianVec N a 4

/-- Standard proper complex Gaussian random vectors satisfy `IsIsotropicColLaw`. -/
theorem isIsotropicColLaw_stdComplexGaussianVec (N : ℕ) :
    IsIsotropicColLaw (properComplexGaussianMeasure (0 : Fin N → ℂ) 1) := by
  rw [isIsotropicColLaw_def]
  refine ⟨inferInstance, fun a ↦ memLp_apply_properComplexGaussianMeasure 0 1 a 2 (by simp),
    fun a b ↦ ?_⟩
  simpa [Matrix.one_apply] using
    integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin N → ℂ) Matrix.PosSemidef.one a b

/-- Fourth-moment (`MemLp ... 2`) bound for `∑ i, ‖(A *ᵥ v) i‖ ^ 2` under a proper complex
Gaussian vector law. -/
theorem memLp_sum_norm_sq_mulVec_stdComplexGaussianVec {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) :
    MemLp (fun v : Fin N → ℂ ↦ ∑ i : Fin M, ‖(A *ᵥ v) i‖ ^ 2) 2
      (properComplexGaussianMeasure (0 : Fin N → ℂ) 1) :=
  memLp_sum_norm_sq_mulVec_of_memLp_four A fun a ↦
    memLp_apply_properComplexGaussianMeasure 0 1 a 4 (by simp)

private lemma memLp_coord_khatriRaoCol {n : ℕ} {d : Fin n → ℕ}
    (ν : (j : Fin n) → Measure (Fin (d j) → ℂ)) [∀ j, IsProbabilityMeasure (ν j)]
    (hmem : ∀ j (s : Fin (d j)) (p : ℝ≥0), p ≠ 0 →
      MemLp (fun v : Fin (d j) → ℂ ↦ v s) (p : ℝ≥0∞) (ν j))
    {N : ℕ} (e : ((j : Fin n) → Fin (d j)) ≃ Fin N) (a : Fin N) {p : ℝ≥0} (hp0 : p ≠ 0) :
    MemLp (fun v : Fin N → ℂ ↦ v a) (p : ℝ≥0∞)
      ((Measure.pi ν).map (fun ω (b : Fin N) ↦ ∏ j : Fin n, ω j (e.symm b j))) := by
  have hmeas_map : Measurable (fun (ω : (j : Fin n) → Fin (d j) → ℂ) (b : Fin N) ↦
      ∏ j : Fin n, ω j (e.symm b j)) :=
    measurable_pi_iff.mpr fun b ↦ Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_pi_apply (e.symm b j)).comp (measurable_pi_apply j)
  rw [memLp_map_measure_iff (measurable_pi_apply a).aestronglyMeasurable hmeas_map.aemeasurable]
  let X : Fin n → ((j : Fin n) → Fin (d j) → ℂ) → ℂ := fun j ω ↦ ω j (e.symm a j)
  have hind : iIndepFun X (Measure.pi ν) :=
    (iIndepFun_pi (μ := ν) (X := fun _ z ↦ z) (fun _ ↦ aemeasurable_id)).comp
      (fun j z ↦ z (e.symm a j)) (fun j ↦ measurable_pi_apply (e.symm a j))
  exact memLp_prod_of_iIndepFun X hind
    (fun j ↦ (measurable_pi_apply (e.symm a j)).comp (measurable_pi_apply j)) hp0
    (fun j ↦ memLp_comp_measurePreserving (measurePreserving_eval ν j) (hmem j (e.symm a j) p hp0))

private lemma isIsotropicColLaw_khatriRaoCol {n : ℕ} {d : Fin n → ℕ}
    (ν : (j : Fin n) → Measure (Fin (d j) → ℂ)) (hiso : ∀ j, IsIsotropicColLaw (ν j))
    (hmem : ∀ j (s : Fin (d j)) (p : ℝ≥0), p ≠ 0 →
      MemLp (fun v : Fin (d j) → ℂ ↦ v s) (p : ℝ≥0∞) (ν j))
    {N : ℕ} (e : ((j : Fin n) → Fin (d j)) ≃ Fin N) :
    IsIsotropicColLaw
      ((Measure.pi ν).map (fun ω (a : Fin N) ↦ ∏ j : Fin n, ω j (e.symm a j))) := by
  have : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ by
    have h := hiso j; rw [isIsotropicColLaw_def] at h; exact h.1
  have hmeas_map : Measurable (fun (ω : (j : Fin n) → Fin (d j) → ℂ) (b : Fin N) ↦
      ∏ j : Fin n, ω j (e.symm b j)) :=
    measurable_pi_iff.mpr fun b ↦ Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_pi_apply (e.symm b j)).comp (measurable_pi_apply j)
  rw [isIsotropicColLaw_def]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hmeas_map.aemeasurable).mpr inferInstance,
    fun a ↦ memLp_coord_khatriRaoCol ν hmem e a two_ne_zero, fun a b ↦ ?_⟩
  have hcont : Continuous (fun ω : Fin N → ℂ ↦ ω a * star (ω b)) := by fun_prop
  rw [integral_map hmeas_map.aemeasurable hcont.aestronglyMeasurable]
  rw [show (fun ω : (j : Fin n) → Fin (d j) → ℂ ↦
      (∏ j : Fin n, ω j (e.symm a j)) * star (∏ j : Fin n, ω j (e.symm b j))) =
      fun ω ↦ ∏ j : Fin n, ω j (e.symm a j) * star (ω j (e.symm b j)) from
    funext fun ω ↦ by rw [star_prod, ← Finset.prod_mul_distrib]]
  let Y : Fin n → ((j : Fin n) → Fin (d j) → ℂ) → ℂ :=
    fun j ω ↦ ω j (e.symm a j) * star (ω j (e.symm b j))
  have hindY : iIndepFun Y (Measure.pi ν) :=
    (iIndepFun_pi (μ := ν) (X := fun _ z ↦ z) (fun _ ↦ aemeasurable_id)).comp
      (fun j z ↦ z (e.symm a j) * star (z (e.symm b j)))
      (fun j ↦ (measurable_pi_apply _).mul
        (continuous_star.measurable.comp (measurable_pi_apply _)))
  rw [hindY.integral_fun_prod_eq_prod_integral fun j ↦ by dsimp only [Y]; fun_prop]
  have hfactor : ∀ j : Fin n, (∫ ω, Y j ω ∂Measure.pi ν) =
      if e.symm a j = e.symm b j then (1 : ℂ) else 0 := fun j ↦ by
    have hcontj : Continuous (fun z : Fin (d j) → ℂ ↦ z (e.symm a j) * star (z (e.symm b j))) := by
      fun_prop
    have heq := (integral_map (μ := Measure.pi ν) (measurable_pi_apply j).aemeasurable
      hcontj.aestronglyMeasurable).symm
    rw [(measurePreserving_eval ν j).map_eq] at heq
    have hiso_j := hiso j; rw [isIsotropicColLaw_def] at hiso_j
    exact heq.trans (hiso_j.2.2 (e.symm a j) (e.symm b j))
  simp_rw [hfactor]
  by_cases hab : a = b
  · subst hab; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun h ↦ hab (e.symm.injective h))
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma realKhatriRaoCol_eq_pi_map {n : ℕ} (d : Fin n → ℕ) {N : ℕ}
    (e : ((j : Fin n) → Fin (d j)) ≃ Fin N) :
    (Measure.pi fun j : Fin n ↦ Measure.pi fun _ : Fin (d j) ↦ gaussianReal 0 1).map
        (fun ω (a : Fin N) ↦ ∏ j : Fin n, ((ω j (e.symm a j) : ℝ) : ℂ)) =
      (Measure.pi fun j : Fin n ↦ (Measure.pi fun _ : Fin (d j) ↦ gaussianReal 0 1).map
          (fun (x : Fin (d j) → ℝ) (i : Fin (d j)) ↦ (x i : ℂ))).map
        (fun (ω : (j : Fin n) → Fin (d j) → ℂ) (a : Fin N) ↦
          ∏ j : Fin n, ω j (e.symm a j)) := by
  have hm_cast : ∀ j : Fin n, Measurable (fun (x : Fin (d j) → ℝ) (i : Fin (d j)) ↦ (x i : ℂ)) :=
    fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Complex.continuous_ofReal.measurable.comp
      (measurable_pi_apply _)
  have hmp_pi : MeasurePreserving (fun (ω : (j : Fin n) → Fin (d j) → ℝ) j i ↦ (ω j i : ℂ))
      (Measure.pi fun j : Fin n ↦ Measure.pi fun _ : Fin (d j) ↦ gaussianReal 0 1)
      (Measure.pi fun j : Fin n ↦ (Measure.pi fun _ : Fin (d j) ↦ gaussianReal 0 1).map
        (fun (x : Fin (d j) → ℝ) (i : Fin (d j)) ↦ (x i : ℂ))) :=
    ⟨measurable_pi_iff.mpr fun j ↦ (hm_cast j).comp (measurable_pi_apply j),
      Measure.pi_map_pi fun j ↦ (hm_cast j).aemeasurable⟩
  have hm_prod : Measurable (fun (ω : (j : Fin n) → Fin (d j) → ℂ) (a : Fin N) ↦
      ∏ j : Fin n, ω j (e.symm a j)) :=
    measurable_pi_iff.mpr fun a ↦ Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_pi_apply (e.symm a j)).comp (measurable_pi_apply j)
  calc (Measure.pi fun j : Fin n ↦ Measure.pi fun _ : Fin (d j) ↦ gaussianReal 0 1).map
        (fun ω (a : Fin N) ↦ ∏ j : Fin n, ((ω j (e.symm a j) : ℝ) : ℂ))
      = (Measure.pi fun j : Fin n ↦ Measure.pi fun _ : Fin (d j) ↦ gaussianReal 0 1).map
          ((fun (ω : (j : Fin n) → Fin (d j) → ℂ) (a : Fin N) ↦ ∏ j : Fin n, ω j (e.symm a j)) ∘
            (fun (ω : (j : Fin n) → Fin (d j) → ℝ) j i ↦ (ω j i : ℂ))) := rfl
    _ = ((Measure.pi fun j : Fin n ↦ Measure.pi fun _ : Fin (d j) ↦ gaussianReal 0 1).map
          (fun ω j i ↦ (ω j i : ℂ))).map _ := (Measure.map_map hm_prod hmp_pi.measurable).symm
    _ = _ := by rw [hmp_pi.map_eq]

/-- A single real Khatri–Rao Gaussian column satisfies `IsIsotropicColLaw`. -/
theorem isIsotropicColLaw_khatriRaoRealGaussianCol {n : ℕ} (d : Fin n → ℕ) {N : ℕ}
    (e : ((j : Fin n) → Fin (d j)) ≃ Fin N) :
    IsIsotropicColLaw
      ((Measure.pi fun j : Fin n ↦ Measure.pi fun _ : Fin (d j) ↦ gaussianReal 0 1).map
        (fun ω (a : Fin N) ↦ ∏ j : Fin n, ((ω j (e.symm a j) : ℝ) : ℂ))) := by
  rw [realKhatriRaoCol_eq_pi_map d e]
  exact isIsotropicColLaw_khatriRaoCol
    (fun j ↦ (Measure.pi fun _ : Fin (d j) ↦ gaussianReal 0 1).map (fun x i ↦ (x i : ℂ)))
    (fun j ↦ isIsotropicColLaw_stdRealGaussianVec (d j))
    (fun j s p _ ↦ memLp_coord_stdRealGaussianVec (d j) s p) e

/-- Fourth-moment (`MemLp ... 2`) bound for `∑ i, ‖(A *ᵥ v) i‖ ^ 2` under a single real
Khatri–Rao Gaussian column law. -/
theorem memLp_sum_norm_sq_mulVec_khatriRaoRealGaussianCol {M N n : ℕ} {d : Fin n → ℕ}
    (e : ((j : Fin n) → Fin (d j)) ≃ Fin N) (A : Matrix (Fin M) (Fin N) ℂ) :
    MemLp (fun v : Fin N → ℂ ↦ ∑ i : Fin M, ‖(A *ᵥ v) i‖ ^ 2) 2
      ((Measure.pi fun j : Fin n ↦ Measure.pi fun _ : Fin (d j) ↦ gaussianReal 0 1).map
        (fun ω (a : Fin N) ↦ ∏ j : Fin n, ((ω j (e.symm a j) : ℝ) : ℂ))) := by
  rw [realKhatriRaoCol_eq_pi_map d e]
  refine memLp_sum_norm_sq_mulVec_of_memLp_four A fun a ↦ ?_
  have : ∀ j : Fin n, IsProbabilityMeasure
      ((Measure.pi fun _ : Fin (d j) ↦ gaussianReal 0 1).map (fun x i ↦ (x i : ℂ))) := fun j ↦ by
    have h := isIsotropicColLaw_stdRealGaussianVec (d j); rw [isIsotropicColLaw_def] at h; exact h.1
  exact memLp_coord_khatriRaoCol
    (fun j ↦ (Measure.pi fun _ : Fin (d j) ↦ gaussianReal 0 1).map (fun x i ↦ (x i : ℂ)))
    (fun j s p _ ↦ memLp_coord_stdRealGaussianVec (d j) s p) e a (p := 4) (by norm_num)

/-- A single complex Khatri–Rao Gaussian column satisfies `IsIsotropicColLaw`. -/
theorem isIsotropicColLaw_khatriRaoComplexGaussianCol {n : ℕ} (d : Fin n → ℕ) {N : ℕ}
    (e : ((j : Fin n) → Fin (d j)) ≃ Fin N) :
    IsIsotropicColLaw
      ((Measure.pi fun j : Fin n ↦ properComplexGaussianMeasure (0 : Fin (d j) → ℂ) 1).map
        (fun ω (a : Fin N) ↦ ∏ j : Fin n, ω j (e.symm a j))) :=
  isIsotropicColLaw_khatriRaoCol
    (fun j ↦ properComplexGaussianMeasure (0 : Fin (d j) → ℂ) 1)
    (fun j ↦ isIsotropicColLaw_stdComplexGaussianVec (d j))
    (fun _ s p _ ↦ memLp_apply_properComplexGaussianMeasure 0 1 s p ENNReal.coe_ne_top) e

/-- Fourth-moment (`MemLp ... 2`) bound for `∑ i, ‖(A *ᵥ v) i‖ ^ 2` under a single complex
Khatri–Rao Gaussian column law. -/
theorem memLp_sum_norm_sq_mulVec_khatriRaoComplexGaussianCol {M N n : ℕ} {d : Fin n → ℕ}
    (e : ((j : Fin n) → Fin (d j)) ≃ Fin N) (A : Matrix (Fin M) (Fin N) ℂ) :
    MemLp (fun v : Fin N → ℂ ↦ ∑ i : Fin M, ‖(A *ᵥ v) i‖ ^ 2) 2
      ((Measure.pi fun j : Fin n ↦ properComplexGaussianMeasure (0 : Fin (d j) → ℂ) 1).map
        (fun ω (a : Fin N) ↦ ∏ j : Fin n, ω j (e.symm a j))) :=
  memLp_sum_norm_sq_mulVec_of_memLp_four A fun a ↦
    memLp_coord_khatriRaoCol
      (fun j ↦ properComplexGaussianMeasure (0 : Fin (d j) → ℂ) 1)
      (fun _ s p _ ↦ memLp_apply_properComplexGaussianMeasure 0 1 s p ENNReal.coe_ne_top)
      e a (p := 4) (by norm_num)

private lemma measurePreserving_cols_pi_matrix {N p : ℕ} {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (M : Measure (Matrix (Fin N) (Fin p) α))
    (hM : MeasurePreserving (fun (X : Matrix (Fin N) (Fin p) α) (q : Fin N × Fin p) ↦ X q.1 q.2)
      M (Measure.pi fun _ : Fin N × Fin p ↦ ν)) :
    MeasurePreserving (fun (X : Matrix (Fin N) (Fin p) α) (c : Fin p) (i : Fin N) ↦ X i c)
      M (Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin N ↦ ν) := by
  let emb : ((c : Fin p) × Fin N) ↪ (Fin N × Fin p) :=
    { toFun := fun q ↦ (q.2, q.1)
      inj' := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Prod.mk.injEq] at h; rw [h.1, h.2] }
  exact ((TauCeti.measurePreserving_piCurry (fun (_ : Fin p) (_ : Fin N) ↦ ν)).comp
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin N × Fin p ↦ ν) emb)).comp hM

private lemma measurePreserving_cols_realGaussianComplexMatrix (N p : ℕ) :
    MeasurePreserving (fun (X : Matrix (Fin N) (Fin p) ℂ) (c : Fin p) (i : Fin N) ↦ X i c)
      (realGaussianComplexMatrix N p)
      (Measure.pi fun _ : Fin p ↦
        (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).map (fun x i ↦ (x i : ℂ))) := by
  have hm_ofReal : Measurable (fun G : Matrix (Fin N) (Fin p) ℝ ↦ G.map Complex.ofReal) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
      Complex.continuous_ofReal.measurable.comp Matrix.measurable_apply
  have hm_cast : Measurable (fun (f : Fin N → ℝ) (i : Fin N) ↦ (f i : ℂ)) :=
    measurable_pi_iff.mpr fun _ ↦ Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)
  have hm_cols : Measurable
      (fun (X : Matrix (Fin N) (Fin p) ℂ) (c : Fin p) (i : Fin N) ↦ X i c) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  refine ⟨hm_cols, ?_⟩
  have hmp1 := measurePreserving_cols_pi_matrix (gaussianReal 0 1) (stdGaussianMatrix N p)
    (measurePreserving_entry_stdGaussianMatrix N p)
  have hmp2 := (measurePreserving_pi _ _ fun _ : Fin p ↦
    (⟨hm_cast, rfl⟩ : MeasurePreserving (fun (x : Fin N → ℝ) (i : Fin N) ↦ (x i : ℂ))
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) _)).comp hmp1
  rw [realGaussianComplexMatrix_def, Measure.map_map hm_cols hm_ofReal]; exact hmp2.map_eq

private lemma iIndepFun_cols_of_map {Ω E : Type*} {p : ℕ} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure E} {col : Fin p → Ω → E}
    (hm : ∀ c, Measurable (col c)) (hcols : μ.map (fun ω c ↦ col c ω) = Measure.pi fun _ ↦ ν)
    (hcol : ∀ c, μ.map (col c) = ν) : iIndepFun col μ := by
  refine (iIndepFun_iff_map_fun_eq_pi_map fun c ↦ (hm c).aemeasurable).mpr ?_
  simp_rw [hcol]; exact hcols

/-- Under `realGaussianComplexMatrix N p`, column `c` has the standard real Gaussian law. -/
theorem map_col_realGaussianComplexMatrix (N p : ℕ) (c : Fin p) :
    (realGaussianComplexMatrix N p).map
        (fun (X : Matrix (Fin N) (Fin p) ℂ) (i : Fin N) ↦ X i c) =
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).map (fun x i ↦ (x i : ℂ)) :=
  ((measurePreserving_eval (fun _ : Fin p ↦
    (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).map (fun x i ↦ (x i : ℂ))) c).comp
    (measurePreserving_cols_realGaussianComplexMatrix N p)).map_eq

/-- Under `realGaussianComplexMatrix N p`, columns are mutually independent. -/
theorem iIndepFun_cols_realGaussianComplexMatrix (N p : ℕ) :
    iIndepFun (fun (c : Fin p) (X : Matrix (Fin N) (Fin p) ℂ) (i : Fin N) ↦ X i c)
      (realGaussianComplexMatrix N p) :=
  iIndepFun_cols_of_map (fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
    (measurePreserving_cols_realGaussianComplexMatrix N p).map_eq
    (map_col_realGaussianComplexMatrix N p)

/-- Under `stdComplexGaussianMatrix N p`, column `c` has law `properComplexGaussianMeasure 0 1`. -/
theorem map_col_stdComplexGaussianMatrix (N p : ℕ) (c : Fin p) :
    (stdComplexGaussianMatrix N p).map
        (fun (X : Matrix (Fin N) (Fin p) ℂ) (i : Fin N) ↦ X i c) =
      properComplexGaussianMeasure (0 : Fin N → ℂ) 1 := by
  have hmp := (measurePreserving_eval (fun _ : Fin p ↦ Measure.pi fun _ : Fin N ↦
    stdComplexScalarMeasure) c).comp (measurePreserving_cols_pi_matrix stdComplexScalarMeasure
    (stdComplexGaussianMatrix N p) (measurePreserving_entry_stdComplexGaussianMatrix N p))
  calc (stdComplexGaussianMatrix N p).map
        (fun (X : Matrix (Fin N) (Fin p) ℂ) (i : Fin N) ↦ X i c)
      = (stdComplexGaussianMatrix N p).map
          (Function.eval c ∘ fun (X : Matrix (Fin N) (Fin p) ℂ) c' i ↦ X i c') := rfl
    _ = Measure.pi fun _ : Fin N ↦ stdComplexScalarMeasure := hmp.map_eq
    _ = properComplexGaussianMeasure (0 : Fin N → ℂ) 1 :=
        (properComplexGaussianMeasure_one_eq_pi N).symm

/-- Under `stdComplexGaussianMatrix N p`, columns are mutually independent. -/
theorem iIndepFun_cols_stdComplexGaussianMatrix (N p : ℕ) :
    iIndepFun (fun (c : Fin p) (X : Matrix (Fin N) (Fin p) ℂ) (i : Fin N) ↦ X i c)
      (stdComplexGaussianMatrix N p) := by
  have hcols := (measurePreserving_cols_pi_matrix stdComplexScalarMeasure
    (stdComplexGaussianMatrix N p) (measurePreserving_entry_stdComplexGaussianMatrix N p)).map_eq
  simp_rw [← properComplexGaussianMeasure_one_eq_pi N] at hcols
  exact iIndepFun_cols_of_map (fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
    hcols (map_col_stdComplexGaussianMatrix N p)

private lemma measurePreserving_repackCols {n p : ℕ} {d : Fin n → ℕ} {α : Type*}
    [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] :
    MeasurePreserving
      (fun (x : ((j : Fin n) × Fin (d j) × Fin p) → α) (c : Fin p) (j : Fin n) (s : Fin (d j)) ↦
        x ⟨j, s, c⟩)
      (Measure.pi fun _ : (j : Fin n) × Fin (d j) × Fin p ↦ ν)
      (Measure.pi fun _ : Fin p ↦ Measure.pi fun j : Fin n ↦ Measure.pi fun _ : Fin (d j) ↦ ν) := by
  let emb : ((c : Fin p) × ((j : Fin n) × Fin (d j))) ↪ ((j : Fin n) × Fin (d j) × Fin p) :=
    { toFun := fun q ↦ ⟨q.2.1, q.2.2, q.1⟩
      inj' := fun ⟨_, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩⟩ h ↦ by cases h; rfl }
  exact ((measurePreserving_pi _ _ fun _ : Fin p ↦
    TauCeti.measurePreserving_piCurry (fun (j : Fin n) (_ : Fin (d j)) ↦ ν)).comp
    (TauCeti.measurePreserving_piCurry (fun (_ : Fin p) (_ : (j : Fin n) × Fin (d j)) ↦ ν))).comp
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : (j : Fin n) × Fin (d j) × Fin p ↦ ν) emb)

private lemma map_cols_khatriRao_generic {n p : ℕ} (d : Fin n → ℕ) {N : ℕ}
    (e : ((j : Fin n) → Fin (d j)) ≃ Fin N) {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    {M : (j : Fin n) → Measure (Matrix (Fin (d j)) (Fin p) α)}
    (hM : ∀ j, MeasurePreserving (fun (G : Matrix (Fin (d j)) (Fin p) α)
        (q : Fin (d j) × Fin p) ↦ G q.1 q.2) (M j) (Measure.pi fun _ : Fin (d j) × Fin p ↦ ν))
    (f : α → ℂ) (hf : Measurable f) :
    (Measure.pi M).map
        (fun Ω (c : Fin p) (a : Fin N) ↦ ∏ j : Fin n, f (Ω j (e.symm a j) c)) =
      Measure.pi fun _ : Fin p ↦
        (Measure.pi fun j : Fin n ↦ Measure.pi fun _ : Fin (d j) ↦ ν).map
          (fun ω (a : Fin N) ↦ ∏ j : Fin n, f (ω j (e.symm a j))) := by
  have hm_prod : Measurable (fun (ω : (j : Fin n) → Fin (d j) → α) (a : Fin N) ↦
      ∏ j : Fin n, f (ω j (e.symm a j))) :=
    measurable_pi_iff.mpr fun a ↦ Finset.measurable_prod Finset.univ fun j _ ↦
      hf.comp ((measurable_pi_apply (e.symm a j)).comp (measurable_pi_apply j))
  exact ((measurePreserving_pi _ _ fun _ : Fin p ↦ (⟨hm_prod, rfl⟩ : MeasurePreserving
    (fun (ω : (j : Fin n) → Fin (d j) → α) (a : Fin N) ↦ ∏ j : Fin n, f (ω j (e.symm a j)))
    (Measure.pi fun j : Fin n ↦ Measure.pi fun _ : Fin (d j) ↦ ν) _)).comp
    ((measurePreserving_repackCols ν).comp (measurePreserving_extractEntry ν hM le_rfl))).map_eq

private lemma measurable_piKhatriRao_cols {n : ℕ} (d : Fin n → ℕ) (p : ℕ) {N : ℕ}
    (e : ((j : Fin n) → Fin (d j)) ≃ Fin N) {α : Type*} [MeasurableSpace α]
    (f : α → ℂ) (hf : Measurable f) :
    Measurable (fun (Ω : (j : Fin n) → Matrix (Fin (d j)) (Fin p) α) (c : Fin p) (a : Fin N) ↦
      Matrix.piKhatriRao (fun j ↦ (Ω j).map f) (e.symm a) c) := by
  simp_rw [Matrix.piKhatriRao_apply, Matrix.map_apply]
  exact measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Finset.measurable_prod
    Finset.univ fun j _ ↦ hf.comp (Matrix.measurable_apply.comp (measurable_pi_apply j))

/-- Under `khatriRaoRealGaussianLaw d p`, all columns form an i.i.d. product of real
Khatri–Rao column laws. -/
theorem map_cols_khatriRaoRealGaussianLaw {n : ℕ} (d : Fin n → ℕ) (p : ℕ) {N : ℕ}
    (e : ((j : Fin n) → Fin (d j)) ≃ Fin N) :
    (khatriRaoRealGaussianLaw d p).map
        (fun Ω (c : Fin p) (a : Fin N) ↦
          Matrix.piKhatriRao (fun j ↦ (Ω j).map Complex.ofReal) (e.symm a) c) =
      Measure.pi fun _ : Fin p ↦
        (Measure.pi fun j : Fin n ↦ Measure.pi fun _ : Fin (d j) ↦ gaussianReal 0 1).map
          (fun ω (a : Fin N) ↦ ∏ j : Fin n, ((ω j (e.symm a j) : ℝ) : ℂ)) := by
  have hfun : (fun (Ω : (j : Fin n) → Matrix (Fin (d j)) (Fin p) ℝ) (c : Fin p) (a : Fin N) ↦
      Matrix.piKhatriRao (fun j ↦ (Ω j).map Complex.ofReal) (e.symm a) c) =
      fun Ω c a ↦ ∏ j : Fin n, ((Ω j (e.symm a j) c : ℝ) : ℂ) := by
    funext Ω c a; simp [Matrix.piKhatriRao_apply]
  rw [khatriRaoRealGaussianLaw_def, hfun]
  exact map_cols_khatriRao_generic d e (gaussianReal 0 1)
    (fun j ↦ measurePreserving_entry_stdGaussianMatrix (d j) p) Complex.ofReal
    Complex.continuous_ofReal.measurable

/-- Under `khatriRaoRealGaussianLaw d p`, column `c` has the real Khatri–Rao column law. -/
theorem map_col_khatriRaoRealGaussianLaw {n : ℕ} (d : Fin n → ℕ) (p : ℕ) {N : ℕ}
    (e : ((j : Fin n) → Fin (d j)) ≃ Fin N) (c : Fin p) :
    (khatriRaoRealGaussianLaw d p).map
        (fun Ω (a : Fin N) ↦
          Matrix.piKhatriRao (fun j ↦ (Ω j).map Complex.ofReal) (e.symm a) c) =
      (Measure.pi fun j : Fin n ↦ Measure.pi fun _ : Fin (d j) ↦ gaussianReal 0 1).map
        (fun ω (a : Fin N) ↦ ∏ j : Fin n, ((ω j (e.symm a j) : ℝ) : ℂ)) := by
  have hcomp : (fun (Ω : (j : Fin n) → Matrix (Fin (d j)) (Fin p) ℝ) (a : Fin N) ↦
      Matrix.piKhatriRao (fun j ↦ (Ω j).map Complex.ofReal) (e.symm a) c) =
      Function.eval c ∘
        fun (Ω : (j : Fin n) → Matrix (Fin (d j)) (Fin p) ℝ) (c : Fin p) (a : Fin N) ↦
          Matrix.piKhatriRao (fun j ↦ (Ω j).map Complex.ofReal) (e.symm a) c := rfl
  rw [hcomp]
  exact ((measurePreserving_eval (fun _ : Fin p ↦
    (Measure.pi fun j : Fin n ↦ Measure.pi fun _ : Fin (d j) ↦ gaussianReal 0 1).map
      (fun ω (a : Fin N) ↦ ∏ j : Fin n, ((ω j (e.symm a j) : ℝ) : ℂ))) c).comp
    ⟨measurable_piKhatriRao_cols d p e Complex.ofReal Complex.continuous_ofReal.measurable,
      map_cols_khatriRaoRealGaussianLaw d p e⟩).map_eq

/-- Under `khatriRaoRealGaussianLaw d p`, columns of the Khatri–Rao product are independent. -/
theorem iIndepFun_cols_khatriRaoRealGaussianLaw {n : ℕ} (d : Fin n → ℕ) (p : ℕ) {N : ℕ}
    (e : ((j : Fin n) → Fin (d j)) ≃ Fin N) :
    iIndepFun (fun (c : Fin p) (Ω : (j : Fin n) → Matrix (Fin (d j)) (Fin p) ℝ) (a : Fin N) ↦
        Matrix.piKhatriRao (fun j ↦ (Ω j).map Complex.ofReal) (e.symm a) c)
      (khatriRaoRealGaussianLaw d p) :=
  iIndepFun_cols_of_map (fun c ↦ (measurable_pi_apply c).comp
      (measurable_piKhatriRao_cols d p e Complex.ofReal Complex.continuous_ofReal.measurable))
    (map_cols_khatriRaoRealGaussianLaw d p e) (map_col_khatriRaoRealGaussianLaw d p e)

/-- Under `khatriRaoComplexGaussianLaw d p`, all columns form an i.i.d. product of complex
Khatri–Rao column laws. -/
theorem map_cols_khatriRaoComplexGaussianLaw {n : ℕ} (d : Fin n → ℕ) (p : ℕ) {N : ℕ}
    (e : ((j : Fin n) → Fin (d j)) ≃ Fin N) :
    (khatriRaoComplexGaussianLaw d p).map
        (fun Ω (c : Fin p) (a : Fin N) ↦ Matrix.piKhatriRao Ω (e.symm a) c) =
      Measure.pi fun _ : Fin p ↦
        (Measure.pi fun j : Fin n ↦ properComplexGaussianMeasure (0 : Fin (d j) → ℂ) 1).map
          (fun ω (a : Fin N) ↦ ∏ j : Fin n, ω j (e.symm a j)) := by
  have hfun : (fun (Ω : (j : Fin n) → Matrix (Fin (d j)) (Fin p) ℂ) (c : Fin p) (a : Fin N) ↦
      Matrix.piKhatriRao Ω (e.symm a) c) =
      fun Ω c a ↦ ∏ j : Fin n, Ω j (e.symm a j) c := by
    funext Ω c a; simp [Matrix.piKhatriRao_apply]
  rw [khatriRaoComplexGaussianLaw_def, hfun]
  have h := map_cols_khatriRao_generic d e stdComplexScalarMeasure
    (fun j ↦ measurePreserving_entry_stdComplexGaussianMatrix (d j) p) id measurable_id
  simp_rw [← properComplexGaussianMeasure_one_eq_pi] at h; exact h

private lemma measurable_piKhatriRao_cols_complex {n : ℕ} (d : Fin n → ℕ) (p : ℕ) {N : ℕ}
    (e : ((j : Fin n) → Fin (d j)) ≃ Fin N) :
    Measurable (fun (Ω : (j : Fin n) → Matrix (Fin (d j)) (Fin p) ℂ) (c : Fin p) (a : Fin N) ↦
      Matrix.piKhatriRao Ω (e.symm a) c) := by
  have hfun : (fun (Ω : (j : Fin n) → Matrix (Fin (d j)) (Fin p) ℂ) (c : Fin p) (a : Fin N) ↦
      Matrix.piKhatriRao Ω (e.symm a) c) =
      fun Ω c a ↦ ∏ j : Fin n, Ω j (e.symm a j) c := by
    funext Ω c a; simp [Matrix.piKhatriRao_apply]
  rw [hfun]
  exact measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Finset.measurable_prod
    Finset.univ fun j _ ↦ Matrix.measurable_apply.comp (measurable_pi_apply j)

/-- Under `khatriRaoComplexGaussianLaw d p`, column `c` has the complex Khatri–Rao column law. -/
theorem map_col_khatriRaoComplexGaussianLaw {n : ℕ} (d : Fin n → ℕ) (p : ℕ) {N : ℕ}
    (e : ((j : Fin n) → Fin (d j)) ≃ Fin N) (c : Fin p) :
    (khatriRaoComplexGaussianLaw d p).map
        (fun Ω (a : Fin N) ↦ Matrix.piKhatriRao Ω (e.symm a) c) =
      (Measure.pi fun j : Fin n ↦ properComplexGaussianMeasure (0 : Fin (d j) → ℂ) 1).map
        (fun ω (a : Fin N) ↦ ∏ j : Fin n, ω j (e.symm a j)) := by
  have hcomp : (fun (Ω : (j : Fin n) → Matrix (Fin (d j)) (Fin p) ℂ) (a : Fin N) ↦
      Matrix.piKhatriRao Ω (e.symm a) c) =
      Function.eval c ∘ fun Ω c a ↦ Matrix.piKhatriRao Ω (e.symm a) c := rfl
  rw [hcomp]
  exact ((measurePreserving_eval (fun _ : Fin p ↦
    (Measure.pi fun j : Fin n ↦ properComplexGaussianMeasure (0 : Fin (d j) → ℂ) 1).map
      (fun ω (a : Fin N) ↦ ∏ j : Fin n, ω j (e.symm a j))) c).comp
    ⟨measurable_piKhatriRao_cols_complex d p e,
      map_cols_khatriRaoComplexGaussianLaw d p e⟩).map_eq

/-- Under `khatriRaoComplexGaussianLaw d p`, columns of the Khatri–Rao product are independent. -/
theorem iIndepFun_cols_khatriRaoComplexGaussianLaw {n : ℕ} (d : Fin n → ℕ) (p : ℕ) {N : ℕ}
    (e : ((j : Fin n) → Fin (d j)) ≃ Fin N) :
    iIndepFun (fun (c : Fin p) (Ω : (j : Fin n) → Matrix (Fin (d j)) (Fin p) ℂ) (a : Fin N) ↦
        Matrix.piKhatriRao Ω (e.symm a) c)
      (khatriRaoComplexGaussianLaw d p) :=
  iIndepFun_cols_of_map (fun c ↦ (measurable_pi_apply c).comp
      (measurable_piKhatriRao_cols_complex d p e))
    (map_cols_khatriRaoComplexGaussianLaw d p e) (map_col_khatriRaoComplexGaussianLaw d p e)

end IsotropyAndMoments

/-! ### 4. Concrete Non-Vacuity Witness (`n = 2, d = 2, p = 2`) -/

section NonVacuityWitness

/-- Concrete `n = 2, d = 2, p = 2` non-vacuity witness for Khatri–Rao randomized QB. -/
theorem exists_fin_two_khatriRaoQB_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2 → Fin 2) ℂ) (Ω₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      A ≠ 0 ∧ A.rank = 2 ∧
        randomizedQB A (Matrix.piKhatriRao (fun j ↦ (Ω₀ j).map Complex.ofReal)) = A ∧
        (∀ᵐ Ω ∂khatriRaoRealGaussianLaw (fun _ : Fin 2 ↦ 2) 2,
          randomizedQB A (Matrix.piKhatriRao (fun j ↦ (Ω j).map Complex.ofReal)) = A) ∧
        (∀ᵐ Ω ∂khatriRaoComplexGaussianLaw (fun _ : Fin 2 ↦ 2) 2,
          randomizedQB A (Matrix.piKhatriRao Ω) = A) := by
  let A : Matrix (Fin 2) (Fin 2 → Fin 2) ℂ := Matrix.of fun r idx ↦
    if idx = (fun _ ↦ r) then (if r = 0 then 1 else Complex.I) else 0
  let Ω₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  have h01 : (fun _ : Fin 2 ↦ (0 : Fin 2)) ≠ (fun _ : Fin 2 ↦ (1 : Fin 2)) := fun h ↦
    zero_ne_one (congrFun h 0)
  have hAne : A ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
    (by simpa [A] using congrFun (congrFun h 0) (fun _ ↦ 0))
  have hsub_det : (A.submatrix id (fun c _ ↦ c)).det ≠ 0 := by
    have hm : A.submatrix id (fun c _ ↦ c) = !![(1 : ℂ), 0; 0, Complex.I] := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [A, h01, h01.symm]
    rw [hm, Matrix.det_fin_two]; simp [Complex.I_ne_zero]
  have hrank : A.rank = 2 := le_antisymm
    (le_trans A.rank_le_card_height (by simp))
    (le_trans (by simp) (rank_ge_of_submatrix_det_ne_zero hsub_det))
  have hdetY : (A * Matrix.piKhatriRao (fun j ↦ (Ω₀ j).map Complex.ofReal)).det ≠ 0 := by
    have hm : A * Matrix.piKhatriRao (fun j ↦ (Ω₀ j).map Complex.ofReal) =
        !![(1 : ℂ), 0; 0, Complex.I] := by
      ext r c
      have hkr : ∀ idx : Fin 2 → Fin 2,
          Matrix.piKhatriRao (fun j ↦ (Ω₀ j).map Complex.ofReal) idx c =
            if idx = (fun _ ↦ c) then (1 : ℂ) else 0 := fun idx ↦ by
        rw [Matrix.piKhatriRao_apply]
        by_cases h : idx = (fun _ ↦ c)
        · subst h; simp [Ω₀]
        · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
          obtain ⟨j, hj⟩ := Function.ne_iff.mp h
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Ω₀, hj])
      simp only [Matrix.mul_apply, hkr, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      fin_cases r <;> fin_cases c <;> simp [A, h01, h01.symm]
    rw [hm, Matrix.det_fin_two]; simp [Complex.I_ne_zero]
  have hexact0 : randomizedQB A (Matrix.piKhatriRao (fun j ↦ (Ω₀ j).map Complex.ofReal)) = A := by
    rw [randomizedQB_eq_self_iff_rank_eq, hrank]
    exact le_antisymm
      (le_trans (A * Matrix.piKhatriRao (fun j ↦ (Ω₀ j).map Complex.ofReal)).rank_le_card_height
        (by simp))
      (le_trans (by simp) (rank_ge_of_submatrix_det_ne_zero (rowIdx := id) (colIdx := id) hdetY))
  exact ⟨A, Ω₀, hAne, hrank, hexact0, khatriRaoQB_exact_real_uniform A (by rw [hrank]),
    khatriRaoQB_exact_complex_uniform A (by rw [hrank])⟩

end NonVacuityWitness

end Papers.arxiv_2504_06475

end

end

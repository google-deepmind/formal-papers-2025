module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. E. Egwe, "Invariant Differential
   Operators on the Heisenberg Group", arXiv:2512.11806, https://arxiv.org/abs/2512.11806.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11806.Solvability

import Papers.arxiv_2512_11806.NonSolvability

/-!
# Generating Basis Linear Independence & Additional Source Discrepancies

This module formalizes:
1. Linear independence of `{X_1, ..., X_n, Y_1, ..., Y_n, T}` in `LeftInvariantPDO n`,
   pointwise tangent-space spanning at every `p : CRHeisenberg n`, and spanning of all
   left-invariant first-order directional derivative fields (`Invariant_DOP_Hn.tex`, `L82`).
2. Source discrepancies refutations for:
   - `L116–117`: non-unitary and conjugate automorphisms of `ℂ` do not induce Heisenberg group
     homomorphisms (`erratum_L117_conj_not_hom`, `erratum_L117_scale_not_hom`).
   - `L145`: $\Delta_{\mathbb{H}_n} \neq \mathcal{L}_0$ (`heisenbergLaplacian_ne_subLaplacian_zero`,
     since $\Delta_{\mathbb{H}_n} = -4 \mathcal{L}_0$).
   - Equation `(3.3)` (`L154–161`): the literal coordinate formulas `literalA` and `literalADag`
     fail left-invariance (`literalA_not_leftInvariant`, `literalADag_not_leftInvariant`) and
     satisfy `literalA ∘ literalADag ≠ Δ_{\mathbb{H}_1}`
     (`literalA_literalADag_ne_heisenbergLaplacian`).

## Main declarations

- `heisenbergGenerators`, `linearIndependent_heisenbergGenerators`,
  `fderiv_coordPull_eq_generators`, `leftInvariant_fderiv_eq_generators`: basis linear
  independence and tangent/left-invariant spanning (`L82`).
- `erratum_L117_conj_not_hom`, `erratum_L117_scale_not_hom`: `L116–117` errata refutations.
- `heisenbergLaplacian_ne_subLaplacian_zero`: `L145` erratum refutation.
- `literalA`, `literalADag`, `literalA_not_leftInvariant`, `literalADag_not_leftInvariant`,
  `literalA_literalADag_ne_heisenbergLaplacian`: literal `(3.3)` errata refutations.

## Source correspondence

- `Invariant_DOP_Hn.tex` §§1–2 (`arXiv:2512.11806`, L82, L116–117, L145, L154–161).
-/

noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Real Topology ComplexConjugate ContDiff

public section

namespace Papers.arxiv_2512_11806

/-! ### 1. Linear Independence & Tangent Spanning of `{X_j, Y_j, T}` (`L82`) -/

section BasisLinearIndependence

/-- The generating family `{X_1, ..., X_n, Y_1, ..., Y_n, T}` in `LeftInvariantPDO n`
(`Invariant_DOP_Hn.tex`, `L82`). -/
def heisenbergGenerators (n : ℕ) : Fin n ⊕ Fin n ⊕ Unit → LeftInvariantPDO n
  | Sum.inl j => pdoX j
  | Sum.inr (Sum.inl j) => pdoY j
  | Sum.inr (Sum.inr ()) => pdoT n

private lemma heisenbergGenerators_inl_aux {n : ℕ} (j : Fin n) :
    heisenbergGenerators n (Sum.inl j) = pdoX j := rfl

private lemma heisenbergGenerators_inr_inl_aux {n : ℕ} (j : Fin n) :
    heisenbergGenerators n (Sum.inr (Sum.inl j)) = pdoY j := rfl

private lemma heisenbergGenerators_inr_inr_aux {n : ℕ} :
    heisenbergGenerators n (Sum.inr (Sum.inr ())) = pdoT n := rfl

/-- Unfolding `heisenbergGenerators` on `Sum.inl j`. -/
@[simp] theorem heisenbergGenerators_inl {n : ℕ} (j : Fin n) :
    heisenbergGenerators n (Sum.inl j) = pdoX j :=
  heisenbergGenerators_inl_aux j

/-- Unfolding `heisenbergGenerators` on `Sum.inr (Sum.inl j)`. -/
@[simp] theorem heisenbergGenerators_inr_inl {n : ℕ} (j : Fin n) :
    heisenbergGenerators n (Sum.inr (Sum.inl j)) = pdoY j :=
  heisenbergGenerators_inr_inl_aux j

/-- Unfolding `heisenbergGenerators` on `Sum.inr (Sum.inr ())`. -/
@[simp] theorem heisenbergGenerators_inr_inr {n : ℕ} :
    heisenbergGenerators n (Sum.inr (Sum.inr ())) = pdoT n :=
  heisenbergGenerators_inr_inr_aux

private def coordProjFn {n : ℕ} (idx : Fin (2 * n + 1)) (p : CRHeisenberg n) : ℂ :=
  ((CRHeisenberg.euclidCoords n p idx : ℝ) : ℂ)

private lemma coordPull_coordProjFn {n : ℕ} (idx : Fin (2 * n + 1)) :
    coordPull (coordProjFn idx) = Complex.ofRealCLM ∘ EuclideanSpace.proj (𝕜 := ℝ) idx := by
  ext w
  change ((CRHeisenberg.euclidCoords n ((CRHeisenberg.euclidCoords n).symm w) idx : ℝ) : ℂ) =
    (w idx : ℂ)
  rw [(CRHeisenberg.euclidCoords n).apply_symm_apply w]

private lemma isSmoothHn_coordProjFn {n : ℕ} (idx : Fin (2 * n + 1)) :
    IsSmoothHn n (coordProjFn idx) := by
  rw [isSmoothHn_iff, show coordProjFn idx ∘ (CRHeisenberg.euclidCoords n).symm =
    coordPull (coordProjFn idx) from rfl, coordPull_coordProjFn]
  exact (Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp
    ((EuclideanSpace.proj (𝕜 := ℝ) idx).contDiff.of_le (by exact_mod_cast le_top))

private lemma fderiv_coordPull_coordProjFn {n : ℕ} (idx : Fin (2 * n + 1))
    (w v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    fderiv ℝ (coordPull (coordProjFn idx)) w v = (v idx : ℂ) := by
  rw [coordPull_coordProjFn, (Complex.ofRealCLM.hasFDerivAt.comp w
    ((EuclideanSpace.proj (𝕜 := ℝ) idx).hasFDerivAt (x := w))).fderiv]
  rfl

private lemma apply_pdoX_coordProjFn_one {n : ℕ} (k : Fin n) (idx : Fin (2 * n + 1)) :
    (pdoX k).apply (coordProjFn idx) 1 = ((exVec k) idx : ℂ) := by
  rw [apply_pdoX k (isSmoothHn_coordProjFn idx),
    leftXC_eq_coord k ((isSmoothHn_coordProjFn idx).differentiable (by simp) _),
    fderiv_coordPull_coordProjFn, fderiv_coordPull_coordProjFn]
  simp

private lemma apply_pdoY_coordProjFn_one {n : ℕ} (k : Fin n) (idx : Fin (2 * n + 1)) :
    (pdoY k).apply (coordProjFn idx) 1 = ((eyVec k) idx : ℂ) := by
  rw [apply_pdoY k (isSmoothHn_coordProjFn idx),
    leftYC_eq_coord k ((isSmoothHn_coordProjFn idx).differentiable (by simp) _),
    fderiv_coordPull_coordProjFn, fderiv_coordPull_coordProjFn]
  simp

private lemma vertTC_coordProjFn {n : ℕ} (idx : Fin (2 * n + 1)) (q : CRHeisenberg n) :
    vertTC (coordProjFn idx) q = ((etVec n) idx : ℂ) := by
  rw [vertTC_eq_coord ((isSmoothHn_coordProjFn idx).differentiable (by simp) _),
    fderiv_coordPull_coordProjFn]

private lemma apply_sum_smul_pdo {n : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (P : ι → LeftInvariantPDO n) {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f)
    (p : CRHeisenberg n) :
    (∑ i ∈ s, c i • P i).apply f p = ∑ i ∈ s, c i * (P i).apply f p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LeftInvariantPDO.apply_add _ _ hf,
      Pi.add_apply, LeftInvariantPDO.apply_smul _ _ hf, ih]

/-- The `2n + 1` generators `{X_1, ..., X_n, Y_1, ..., Y_n, T}` are linearly independent over
`ℂ` in `LeftInvariantPDO n` (`Invariant_DOP_Hn.tex`, `L82`). -/
theorem linearIndependent_heisenbergGenerators (n : ℕ) :
    LinearIndependent ℂ (heisenbergGenerators n) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc α ↦ ?_
  have heval (idx : Fin (2 * n + 1)) :
      (∑ k : Fin n, c (Sum.inl k) * ((exVec k) idx : ℂ)) +
        (∑ k : Fin n, c (Sum.inr (Sum.inl k)) * ((eyVec k) idx : ℂ)) +
        c (Sum.inr (Sum.inr ())) * ((etVec n) idx : ℂ) = 0 := by
    have h0 := congrArg (fun P : LeftInvariantPDO n ↦ P.apply (coordProjFn idx) 1) hc
    rw [apply_sum_smul_pdo Finset.univ c (heisenbergGenerators n)
        (isSmoothHn_coordProjFn idx) 1,
      LeftInvariantPDO.apply_zero, Pi.zero_apply, Fintype.sum_sum_type,
      Fintype.sum_sum_type] at h0
    have hunit : (∑ u : Unit, c (Sum.inr (Sum.inr u)) *
        (heisenbergGenerators n (Sum.inr (Sum.inr u))).apply (coordProjFn idx) 1) =
        c (Sum.inr (Sum.inr ())) * (pdoT n).apply (coordProjFn idx) 1 := by simp
    rw [hunit] at h0
    simp only [heisenbergGenerators_inl, heisenbergGenerators_inr_inl,
      apply_pdoX_coordProjFn_one, apply_pdoY_coordProjFn_one,
      apply_pdoT (isSmoothHn_coordProjFn idx), vertTC_coordProjFn, ← add_assoc] at h0
    exact h0
  rcases α with j | j | ⟨⟩
  · have h := heval (xIdx j)
    simp only [exVec_xIdx, eyVec_xIdx, etVec_xIdx, Complex.ofReal_zero, mul_zero,
      Finset.sum_const_zero, add_zero] at h
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)] at h
    simpa using h
  · have h := heval (yIdx j)
    simp only [exVec_yIdx, eyVec_yIdx, etVec_yIdx, Complex.ofReal_zero, mul_zero,
      Finset.sum_const_zero, zero_add, add_zero] at h
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)] at h
    simpa using h
  · have h := heval (tIdx n)
    simpa [exVec_tIdx, eyVec_tIdx, etVec_tIdx] using h

private lemma euclidSpace_finset_sum_apply {m : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (∑ a ∈ s, g a) i = ∑ a ∈ s, g a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

private lemma euclidVec_eq_sum {n : ℕ} (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    v = (∑ j : Fin n, (v (xIdx j) • exVec j + v (yIdx j) • eyVec j)) + v (tIdx n) • etVec n := by
  ext i
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclidSpace_finset_sum_apply]
  generalize h : (CRHeisenberg.coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h
  subst hi
  rcases idx with (k | k) | ⟨⟩
  · change v (xIdx k) = (∑ j : Fin n, (v (xIdx j) • exVec j + v (yIdx j) • eyVec j) (xIdx k)) +
      v (tIdx n) * (etVec n) (xIdx k)
    have hpt : ∀ j : Fin n, (v (xIdx j) • exVec j + v (yIdx j) • eyVec j) (xIdx k) =
        if j = k then v (xIdx k) else 0 := fun j ↦ by
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        exVec_xIdx, eyVec_xIdx, mul_zero, add_zero]
      split_ifs with hjk
      · subst hjk; simp
      · simp
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, etVec_xIdx, mul_zero,
      add_zero]
  · change v (yIdx k) = (∑ j : Fin n, (v (xIdx j) • exVec j + v (yIdx j) • eyVec j) (yIdx k)) +
      v (tIdx n) * (etVec n) (yIdx k)
    have hpt : ∀ j : Fin n, (v (xIdx j) • exVec j + v (yIdx j) • eyVec j) (yIdx k) =
        if j = k then v (yIdx k) else 0 := fun j ↦ by
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        exVec_yIdx, eyVec_yIdx, mul_zero, zero_add]
      split_ifs with hjk
      · subst hjk; simp
      · simp
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, etVec_yIdx, mul_zero,
      add_zero]
  · change v (tIdx n) = (∑ j : Fin n, (v (xIdx j) • exVec j + v (yIdx j) • eyVec j) (tIdx n)) +
      v (tIdx n) * (etVec n) (tIdx n)
    have hpt : ∀ j : Fin n, (v (xIdx j) • exVec j + v (yIdx j) • eyVec j) (tIdx n) = 0 :=
      fun j ↦ by simp [exVec_tIdx, eyVec_tIdx]
    simp only [hpt, Finset.sum_const_zero, zero_add, etVec_tIdx, mul_one]

/-- Pointwise tangent-space spanning at any `p : CRHeisenberg n`: every directional Fréchet
derivative of `coordPull f` is an explicit linear combination of `{leftXC j, leftYC j, vertTC}`
(`Invariant_DOP_Hn.tex`, `L82`). -/
theorem fderiv_coordPull_eq_generators {n : ℕ} {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f)
    (p : CRHeisenberg n) (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    fderiv ℝ (coordPull f) (CRHeisenberg.euclidCoords n p) v =
      (∑ j : Fin n,
        (((v (xIdx j) : ℝ) : ℂ) * leftXC j f p +
          ((v (yIdx j) : ℝ) : ℂ) * leftYC j f p)) +
        ((v (tIdx n) +
          2 * ∑ j : Fin n,
            ((p.horiz j).re * v (yIdx j) - (p.horiz j).im * v (xIdx j)) : ℝ) : ℂ) *
          vertTC f p := by
  let L := fderiv ℝ (coordPull f) (CRHeisenberg.euclidCoords n p)
  have hd : DifferentiableAt ℝ (coordPull f) (CRHeisenberg.euclidCoords n p) :=
    hf.differentiable (by simp) _
  have hv := congrArg L (euclidVec_eq_sum v)
  change L v = L ((∑ j : Fin n, (v (xIdx j) • exVec j + v (yIdx j) • eyVec j)) +
    v (tIdx n) • etVec n) at hv
  rw [map_add, map_sum, map_smul, Complex.real_smul] at hv
  have hterm : ∀ j : Fin n, L (v (xIdx j) • exVec j + v (yIdx j) • eyVec j) =
      (((v (xIdx j) : ℝ) : ℂ) * leftXC j f p +
        ((v (yIdx j) : ℝ) : ℂ) * leftYC j f p) +
        ((2 * ((p.horiz j).re * v (yIdx j) - (p.horiz j).im * v (xIdx j)) : ℝ) : ℂ) *
          vertTC f p := fun j ↦ by
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    have hLx : L (exVec j) = leftXC j f p - ((2 * (p.horiz j).im : ℝ) : ℂ) * vertTC f p := by
      have hx := leftXC_eq_coord j hd
      have ht := vertTC_eq_coord hd
      change leftXC j f p = L (exVec j) + ((2 * (p.horiz j).im : ℝ) : ℂ) * L (etVec n) at hx
      change vertTC f p = L (etVec n) at ht
      rw [hx, ht]; ring
    have hLy : L (eyVec j) = leftYC j f p + ((2 * (p.horiz j).re : ℝ) : ℂ) * vertTC f p := by
      have hy := leftYC_eq_coord j hd
      have ht := vertTC_eq_coord hd
      change leftYC j f p = L (eyVec j) - ((2 * (p.horiz j).re : ℝ) : ℂ) * L (etVec n) at hy
      change vertTC f p = L (etVec n) at ht
      rw [hy, ht]; ring
    rw [hLx, hLy]; push_cast; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum] at hv
  rw [← Finset.mul_sum] at hv
  have hL : L (etVec n) = vertTC f p := (vertTC_eq_coord hd).symm
  rw [hv, hL, Finset.sum_add_distrib]
  push_cast; ring

/-- Any left-invariant first-order directional derivative operator on `CRHeisenberg n` is a
constant linear combination of `{leftXC j, leftYC j, vertTC}` (`Invariant_DOP_Hn.tex`, `L82`). -/
theorem leftInvariant_fderiv_eq_generators {n : ℕ}
    (V : CRHeisenberg n → EuclideanSpace ℝ (Fin (2 * n + 1)))
    (hV : ∀ f : CRHeisenberg n → ℂ, IsSmoothHn n f → ∀ g p : CRHeisenberg n,
      fderiv ℝ (coordPull (fun q ↦ f (g * q))) (CRHeisenberg.euclidCoords n p) (V p) =
        fderiv ℝ (coordPull f) (CRHeisenberg.euclidCoords n (g * p)) (V (g * p)))
    {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) (p : CRHeisenberg n) :
    fderiv ℝ (coordPull f) (CRHeisenberg.euclidCoords n p) (V p) =
      (∑ j : Fin n, (((V 1 (xIdx j) : ℝ) : ℂ) * leftXC j f p +
        ((V 1 (yIdx j) : ℝ) : ℂ) * leftYC j f p)) +
        ((V 1 (tIdx n) : ℝ) : ℂ) * vertTC f p := by
  have h1 := (hV f hf p 1).symm
  rw [mul_one] at h1
  rw [h1, fderiv_coordPull_eq_generators (hf.comp_mul_left p) 1 (V 1)]
  simp [leftXC_mul_left, leftYC_mul_left, vertTC_mul_left]

end BasisLinearIndependence

/-! ### 2. Source Discrepancies Refutations (`L116–117`, `L145`, and Literal `(3.3)`) -/

section ErrataL117L145And33

/-- Erratum for `Invariant_DOP_Hn.tex` `L116–117`: complex conjugation `z ↦ \bar z` is a field
automorphism of `ℂ`, yet for every `n ≥ 1`, `(z, t) ↦ (\bar z, t)` is not a group homomorphism
on `CRHeisenberg n`. -/
theorem erratum_L117_conj_not_hom (n : ℕ) [NeZero n] :
    ¬ ∃ φ : CRHeisenberg n →* CRHeisenberg n, ∀ p : CRHeisenberg n,
      φ p = ⟨WithLp.toLp 2 (fun j ↦ starRingEnd ℂ (p.horiz j)), p.vert⟩ := by
  rintro ⟨φ, hφ⟩
  let p : CRHeisenberg n := ⟨EuclideanSpace.single 0 1, 0⟩
  let q : CRHeisenberg n := ⟨EuclideanSpace.single 0 Complex.I, 0⟩
  have hmul := congrArg CRHeisenberg.vert (φ.map_mul p q)
  rw [hφ (p * q), hφ p, hφ q] at hmul
  have hpq : (p * q).vert = -2 := by
    simp only [p, q, CRHeisenberg.mul_vert, add_zero, PiLp.inner_apply, RCLike.inner_apply]
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  have hconj : ((⟨WithLp.toLp 2 (fun j ↦ starRingEnd ℂ (p.horiz j)), p.vert⟩ : CRHeisenberg n) *
      ⟨WithLp.toLp 2 (fun j ↦ starRingEnd ℂ (q.horiz j)), q.vert⟩).vert = 2 := by
    simp only [p, q, CRHeisenberg.mul_vert, add_zero, PiLp.inner_apply, RCLike.inner_apply]
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  dsimp only at hmul
  rw [hpq, hconj] at hmul
  norm_num at hmul

/-- Erratum for `Invariant_DOP_Hn.tex` `L116–117`: for every `n ≥ 1` and `c : ℂ` with
`‖c‖ ≠ 1` (in particular every non-unitary `ℂ`-linear automorphism `z ↦ c z`), the map
`(z, t) ↦ (c z, t)` is not a group homomorphism on `CRHeisenberg n`. -/
theorem erratum_L117_scale_not_hom (n : ℕ) [NeZero n] {c : ℂ} (hc : ‖c‖ ≠ 1) :
    ¬ ∃ φ : CRHeisenberg n →* CRHeisenberg n, ∀ p : CRHeisenberg n,
      φ p = ⟨c • p.horiz, p.vert⟩ := by
  rintro ⟨φ, hφ⟩
  let p : CRHeisenberg n := ⟨EuclideanSpace.single 0 1, 0⟩
  let q : CRHeisenberg n := ⟨EuclideanSpace.single 0 Complex.I, 0⟩
  have hmul := congrArg CRHeisenberg.vert (φ.map_mul p q)
  rw [hφ (p * q), hφ p, hφ q] at hmul
  have hin : inner ℂ q.horiz p.horiz = -Complex.I := by
    simp only [p, q, PiLp.inner_apply, RCLike.inner_apply]
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  have hpq : (p * q).vert = -2 := by rw [CRHeisenberg.mul_vert]; simp [p, q, hin]
  have hscale : ((⟨c • p.horiz, p.vert⟩ : CRHeisenberg n) *
      ⟨c • q.horiz, q.vert⟩).vert = -2 * ‖c‖ ^ 2 := by
    rw [CRHeisenberg.mul_vert, inner_smul_left, inner_smul_right, hin]
    have hcc : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp only [p, q]
    rw [zero_add, zero_add, ← mul_assoc, hcc]
    simp only [mul_neg, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    ring
  dsimp only at hmul
  rw [hpq, hscale] at hmul
  have hsq : ‖c‖ ^ 2 = 1 := by linarith
  exact hc (by nlinarith [norm_nonneg c])

/-- Erratum for `Invariant_DOP_Hn.tex` `L145`: for every `n ≥ 1`, the Heisenberg Laplacian
$\Delta_{\mathbb{H}_n} = \sum_j (X_j^2 + Y_j^2)$ does not equal $\mathcal{L}_0$ (in fact
$\Delta_{\mathbb{H}_n} = -4 \mathcal{L}_0$). -/
theorem heisenbergLaplacian_ne_subLaplacian_zero (n : ℕ) [NeZero n] :
    heisenbergLaplacian n ≠ subLaplacian n 0 := by
  intro h
  have h5 : (5 : ℂ) • heisenbergLaplacian n = 0 := by
    have h4 := heisenbergLaplacian_eq_neg_four_subLaplacian_zero n
    rw [← h] at h4
    calc (5 : ℂ) • heisenbergLaplacian n
        = heisenbergLaplacian n - (-4 : ℂ) • heisenbergLaplacian n := by module
      _ = 0 := by rw [← h4, sub_self]
  have hHL : heisenbergLaplacian n = 0 := by
    have h1 := congrArg (fun P : LeftInvariantPDO n ↦ (1 / 5 : ℂ) • P) h5
    rw [smul_smul, smul_zero] at h1
    simpa using h1
  have hsub : subLaplacian n 0 = 0 := h.symm.trans hHL
  exact paperSubLaplacian_L140_ne_subLaplacian (n := n) 0
    (by rw [hHL, hsub, smul_zero, mul_zero, zero_smul, add_zero])

/-- Literal first-order operator $A = \partial_x - i \partial_y + (2y - 2ix)\partial_t$ from
equation `(3.3)` (`Invariant_DOP_Hn.tex`, `L157–159`). -/
def literalA (f : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) : ℂ :=
  let df := fderiv ℝ (coordPull f) (CRHeisenberg.euclidCoords 1 p)
  df (exVec 0) - Complex.I * df (eyVec 0) +
    (((2 * (p.horiz 0).im : ℝ) : ℂ) - 2 * Complex.I * ((p.horiz 0).re : ℂ)) * df (etVec 1)

/-- Literal first-order operator $A^\dagger = \partial_x + i \partial_y + (2y + 2ix)\partial_t$
from equation `(3.3)` (`Invariant_DOP_Hn.tex`, `L159–161`). -/
def literalADag (f : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) : ℂ :=
  let df := fderiv ℝ (coordPull f) (CRHeisenberg.euclidCoords 1 p)
  df (exVec 0) + Complex.I * df (eyVec 0) +
    (((2 * (p.horiz 0).im : ℝ) : ℂ) + 2 * Complex.I * ((p.horiz 0).re : ℂ)) * df (etVec 1)

private lemma literalA_def_aux (f : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) :
    literalA f p =
      let df := fderiv ℝ (coordPull f) (CRHeisenberg.euclidCoords 1 p)
      df (exVec 0) - Complex.I * df (eyVec 0) +
        (((2 * (p.horiz 0).im : ℝ) : ℂ) - 2 * Complex.I * ((p.horiz 0).re : ℂ)) * df (etVec 1) :=
  rfl

private lemma literalADag_def_aux (f : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) :
    literalADag f p =
      let df := fderiv ℝ (coordPull f) (CRHeisenberg.euclidCoords 1 p)
      df (exVec 0) + Complex.I * df (eyVec 0) +
        (((2 * (p.horiz 0).im : ℝ) : ℂ) + 2 * Complex.I * ((p.horiz 0).re : ℂ)) * df (etVec 1) :=
  rfl

/-- Coordinate definition of `literalA` (`Invariant_DOP_Hn.tex`, `L157–159`). -/
theorem literalA_def (f : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) :
    literalA f p =
      let df := fderiv ℝ (coordPull f) (CRHeisenberg.euclidCoords 1 p)
      df (exVec 0) - Complex.I * df (eyVec 0) +
        (((2 * (p.horiz 0).im : ℝ) : ℂ) - 2 * Complex.I * ((p.horiz 0).re : ℂ)) * df (etVec 1) :=
  literalA_def_aux f p

/-- Coordinate definition of `literalADag` (`Invariant_DOP_Hn.tex`, `L159–161`). -/
theorem literalADag_def (f : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) :
    literalADag f p =
      let df := fderiv ℝ (coordPull f) (CRHeisenberg.euclidCoords 1 p)
      df (exVec 0) + Complex.I * df (eyVec 0) +
        (((2 * (p.horiz 0).im : ℝ) : ℂ) + 2 * Complex.I * ((p.horiz 0).re : ℂ)) * df (etVec 1) :=
  literalADag_def_aux f p

private lemma literalA_eq_generators {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hf : DifferentiableAt ℝ (coordPull f) (CRHeisenberg.euclidCoords 1 p)) :
    literalA f p = leftXC 0 f p - Complex.I * leftYC 0 f p -
      (4 * Complex.I * ((p.horiz 0).re : ℂ)) * vertTC f p := by
  rw [literalA_def, leftXC_eq_coord 0 hf, leftYC_eq_coord 0 hf, vertTC_eq_coord hf]
  push_cast; ring

private lemma literalADag_eq_generators {f : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hf : DifferentiableAt ℝ (coordPull f) (CRHeisenberg.euclidCoords 1 p)) :
    literalADag f p = leftXC 0 f p + Complex.I * leftYC 0 f p +
      (4 * Complex.I * ((p.horiz 0).re : ℂ)) * vertTC f p := by
  rw [literalADag_def, leftXC_eq_coord 0 hf, leftYC_eq_coord 0 hf, vertTC_eq_coord hf]
  push_cast; ring

/-- Erratum for literal `(3.3)` (`Invariant_DOP_Hn.tex`, `L157–159`): because of the reversed sign
`- 2ix` in `(2y - 2ix) ∂_t`, `literalA` is not left-invariant. -/
theorem literalA_not_leftInvariant :
    ¬ ∀ f : CRHeisenberg 1 → ℂ, IsSmoothHn 1 f → ∀ g p : CRHeisenberg 1,
      literalA (fun q ↦ f (g * q)) p = literalA f (g * p) := by
  intro h
  let f : CRHeisenberg 1 → ℂ := coordProjFn (tIdx 1)
  have hf : IsSmoothHn 1 f := isSmoothHn_coordProjFn (tIdx 1)
  let g : CRHeisenberg 1 := ⟨EuclideanSpace.single 0 1, 0⟩
  have hgp := h f hf g 1
  rw [literalA_eq_generators ((hf.comp_mul_left g).differentiable (by simp) _),
    literalA_eq_generators (hf.differentiable (by simp) _),
    leftXC_mul_left, leftYC_mul_left, vertTC_mul_left, mul_one,
    vertTC_coordProjFn (tIdx 1) g, etVec_tIdx] at hgp
  have hx1 : ((1 : CRHeisenberg 1).horiz 0).re = 0 := by simp
  have hxg : (g.horiz 0).re = 1 := by simp [g]
  rw [hx1, hxg] at hgp
  simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, sub_zero, mul_one] at hgp
  have him := congrArg Complex.im hgp
  simp only [Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.I_re, Complex.I_im] at him
  linarith

/-- Erratum for literal `(3.3)` (`Invariant_DOP_Hn.tex`, `L159–161`): because of the reversed sign
`+ 2ix` in `(2y + 2ix) ∂_t`, `literalADag` is not left-invariant. -/
theorem literalADag_not_leftInvariant :
    ¬ ∀ f : CRHeisenberg 1 → ℂ, IsSmoothHn 1 f → ∀ g p : CRHeisenberg 1,
      literalADag (fun q ↦ f (g * q)) p = literalADag f (g * p) := by
  intro h
  let f : CRHeisenberg 1 → ℂ := coordProjFn (tIdx 1)
  have hf : IsSmoothHn 1 f := isSmoothHn_coordProjFn (tIdx 1)
  let g : CRHeisenberg 1 := ⟨EuclideanSpace.single 0 1, 0⟩
  have hgp := h f hf g 1
  rw [literalADag_eq_generators ((hf.comp_mul_left g).differentiable (by simp) _),
    literalADag_eq_generators (hf.differentiable (by simp) _),
    leftXC_mul_left, leftYC_mul_left, vertTC_mul_left, mul_one,
    vertTC_coordProjFn (tIdx 1) g, etVec_tIdx] at hgp
  have hx1 : ((1 : CRHeisenberg 1).horiz 0).re = 0 := by simp
  have hxg : (g.horiz 0).re = 1 := by simp [g]
  rw [hx1, hxg] at hgp
  simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, add_zero, mul_one] at hgp
  have him := congrArg Complex.im hgp
  simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.I_re, Complex.I_im] at him
  linarith

private def ytFirstFDerivLM :
    EuclideanSpace ℝ (Fin (2 * 1 + 1)) →L[ℝ]
      (EuclideanSpace ℝ (Fin (2 * 1 + 1)) →L[ℝ] ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦
        Complex.ofRealCLM.comp
          (w (yIdx 0) • EuclideanSpace.proj (𝕜 := ℝ) (tIdx 1) +
           w (tIdx 1) • EuclideanSpace.proj (𝕜 := ℝ) (yIdx 0))
      map_add' := fun u v ↦ by ext ξ; simp [add_smul, Complex.ofRealCLM_apply]; ring
      map_smul' := fun c u ↦ by ext ξ; simp [smul_smul, Complex.ofRealCLM_apply] }

private lemma ytFirstFDerivLM_apply (w v : EuclideanSpace ℝ (Fin (2 * 1 + 1))) :
    ytFirstFDerivLM w v =
      ((w (yIdx 0) * v (tIdx 1) + w (tIdx 1) * v (yIdx 0) : ℝ) : ℂ) := by
  simp only [ytFirstFDerivLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  rfl

/-- Erratum for literal `(3.3)` (`Invariant_DOP_Hn.tex`, `L154–161`): composing the literal
`(3.3)` operators `literalA ∘ literalADag` does not equal $\Delta_{\mathbb{H}_1}$ (not only
because of `-4i T`, but also because the swapped `± 2ix` signs flip `-4x ∂_y ∂_t` to
`+4x ∂_y ∂_t`). -/
theorem literalA_literalADag_ne_heisenbergLaplacian :
    ¬ ∀ f : CRHeisenberg 1 → ℂ, IsSmoothHn 1 f →
      ∀ p : CRHeisenberg 1, literalA (literalADag f) p = (heisenbergLaplacian 1).apply f p := by
  intro h
  let f : CRHeisenberg 1 → ℂ := fun q ↦ (((q.horiz 0).im * q.vert : ℝ) : ℂ)
  let p₀ : CRHeisenberg 1 := ⟨EuclideanSpace.single 0 1, 0⟩
  have hp0_re : (p₀.horiz 0).re = 1 := by simp [p₀]
  have hp0_im : (p₀.horiz 0).im = 0 := by simp [p₀]
  have hcp : coordPull f = fun w ↦ ((yCoord 0 w * tCoord w : ℝ) : ℂ) := by
    ext w
    have hy := yCoord_euclidCoords (n := 1) 0 ((CRHeisenberg.euclidCoords 1).symm w)
    have ht := tCoord_euclidCoords (n := 1) ((CRHeisenberg.euclidCoords 1).symm w)
    rw [(CRHeisenberg.euclidCoords 1).apply_symm_apply w] at hy ht
    change (((((CRHeisenberg.euclidCoords 1).symm w).horiz 0).im *
      ((CRHeisenberg.euclidCoords 1).symm w).vert : ℝ) : ℂ) = _
    rw [hy, ht]
  have hf : IsSmoothHn 1 f := by
    rw [isSmoothHn_iff, show f ∘ (CRHeisenberg.euclidCoords 1).symm = coordPull f from rfl, hcp]
    exact (Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp
      ((contDiff_yCoord 0).mul contDiff_tCoord)
  have hfderiv1 : ∀ w : EuclideanSpace ℝ (Fin (2 * 1 + 1)),
      fderiv ℝ (coordPull f) w = ytFirstFDerivLM w := fun w ↦ by
    have hmul := ((EuclideanSpace.proj (𝕜 := ℝ) (yIdx 0)).hasFDerivAt (x := w)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (tIdx 1)).hasFDerivAt (x := w))
    have hcomp := Complex.ofRealCLM.hasFDerivAt.comp w hmul
    have hfun : (Complex.ofRealCLM ∘
        (⇑(EuclideanSpace.proj (𝕜 := ℝ) (yIdx 0)) *
          ⇑(EuclideanSpace.proj (𝕜 := ℝ) (tIdx 1)))) = coordPull f := by
      ext u; rw [hcp]; rfl
    rw [hfun] at hcomp
    exact hcomp.fderiv
  have hfderiv2 : ∀ w : EuclideanSpace ℝ (Fin (2 * 1 + 1)),
      fderiv ℝ (fderiv ℝ (coordPull f)) w = ytFirstFDerivLM := fun w ↦ by
    rw [funext hfderiv1]; exact ytFirstFDerivLM.hasFDerivAt.fderiv
  let w₀ := CRHeisenberg.euclidCoords 1 p₀
  have hx0 : xCoord 0 w₀ = 1 := by simp [w₀, p₀]
  have hy0 : yCoord 0 w₀ = 0 := by simp [w₀, p₀]
  have hRHS : (heisenbergLaplacian 1).apply f p₀ = -4 := by
    have h0 := coordPull_heisenbergLaplacian hf w₀
    rw [coordPull_euclidCoords, Fin.sum_univ_one] at h0
    simp only [hfderiv2, ytFirstFDerivLM_apply, exVec_yIdx, exVec_tIdx, eyVec_yIdx, eyVec_tIdx,
      etVec_yIdx, etVec_tIdx, ↓reduceIte, mul_zero, mul_one, add_zero,
      Complex.ofReal_zero, Complex.ofReal_one] at h0
    rw [h0, hx0]; norm_num
  have hcp_dag : coordPull (literalADag f) = fun w ↦
      Complex.I * (w (tIdx 1) : ℂ) +
        (2 * (w (yIdx 0) : ℂ) + 2 * Complex.I * (w (xIdx 0) : ℂ)) * (w (yIdx 0) : ℂ) := by
    ext w
    change literalADag f ((CRHeisenberg.euclidCoords 1).symm w) = _
    rw [literalADag_def, (CRHeisenberg.euclidCoords 1).apply_symm_apply w, hfderiv1 w]
    simp only [ytFirstFDerivLM_apply, exVec_yIdx, exVec_tIdx, eyVec_yIdx, eyVec_tIdx,
      etVec_yIdx, etVec_tIdx, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero]
    have hx := xCoord_euclidCoords (n := 1) 0 ((CRHeisenberg.euclidCoords 1).symm w)
    have hy := yCoord_euclidCoords (n := 1) 0 ((CRHeisenberg.euclidCoords 1).symm w)
    rw [(CRHeisenberg.euclidCoords 1).apply_symm_apply w] at hx hy
    change w (xIdx 0) = (((CRHeisenberg.euclidCoords 1).symm w).horiz 0).re at hx
    change w (yIdx 0) = (((CRHeisenberg.euclidCoords 1).symm w).horiz 0).im at hy
    rw [hx, hy]; push_cast; ring
  let Lx : EuclideanSpace ℝ (Fin (2 * 1 + 1)) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (xIdx 0))
  let Ly : EuclideanSpace ℝ (Fin (2 * 1 + 1)) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (yIdx 0))
  let Lt : EuclideanSpace ℝ (Fin (2 * 1 + 1)) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (tIdx 1))
  have hd_t : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (2 * 1 + 1)) ↦ (w (tIdx 1) : ℂ))
      Lt w₀ :=
    Complex.ofRealCLM.hasFDerivAt.comp w₀
      ((EuclideanSpace.proj (𝕜 := ℝ) (tIdx 1)).hasFDerivAt (x := w₀))
  have hd_y : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (2 * 1 + 1)) ↦ (w (yIdx 0) : ℂ))
      Ly w₀ :=
    Complex.ofRealCLM.hasFDerivAt.comp w₀
      ((EuclideanSpace.proj (𝕜 := ℝ) (yIdx 0)).hasFDerivAt (x := w₀))
  have hd_x : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (2 * 1 + 1)) ↦ (w (xIdx 0) : ℂ))
      Lx w₀ :=
    Complex.ofRealCLM.hasFDerivAt.comp w₀
      ((EuclideanSpace.proj (𝕜 := ℝ) (xIdx 0)).hasFDerivAt (x := w₀))
  have hd_dag : HasFDerivAt (coordPull (literalADag f))
      (Complex.I • Lt + (2 * Complex.I) • Ly) w₀ := by
    have hcoeff := (hd_y.const_mul 2).add (hd_x.const_mul (2 * Complex.I))
    have hprod := (hd_t.const_mul Complex.I).add (hcoeff.mul hd_y)
    have hfun : ((fun y ↦ Complex.I * (y (tIdx 1) : ℂ)) +
        ((fun y ↦ 2 * (y (yIdx 0) : ℂ)) + (fun y ↦ 2 * Complex.I * (y (xIdx 0) : ℂ))) *
          (fun w ↦ (w (yIdx 0) : ℂ))) = coordPull (literalADag f) := by
      ext w; rw [hcp_dag]; simp
    rw [hfun] at hprod
    refine hprod.congr_fderiv ?_
    ext v
    have hx0' : w₀ (xIdx 0) = 1 := hx0
    have hy0' : w₀ (yIdx 0) = 0 := hy0
    simp [hx0', hy0']
  have hLt (v : EuclideanSpace ℝ (Fin (2 * 1 + 1))) : Lt v = (v (tIdx 1) : ℂ) := rfl
  have hLy (v : EuclideanSpace ℝ (Fin (2 * 1 + 1))) : Ly v = (v (yIdx 0) : ℂ) := rfl
  have hLHS : literalA (literalADag f) p₀ = 4 := by
    rw [literalA_def, hd_dag.fderiv, hp0_re, hp0_im]
    simp only [add_apply, smul_apply, smul_eq_mul, hLt, hLy, exVec_tIdx, exVec_yIdx,
      eyVec_tIdx, eyVec_yIdx, etVec_tIdx, etVec_yIdx]
    ring_nf
    simp [Complex.I_sq]
    norm_num
  have heq := h f hf p₀
  rw [hLHS, hRHS] at heq
  norm_num at heq

end ErrataL117L145And33

end Papers.arxiv_2512_11806

end

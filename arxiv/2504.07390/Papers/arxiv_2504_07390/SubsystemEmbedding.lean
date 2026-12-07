module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshihiro Yada, Ryotaro Suzuki, Yosuke
   Mitsuhashi, Nobuyuki Yoshioka, "Non-Haar random circuits form unitary designs as fast as Haar
   random circuits", arXiv:2504.07390, https://arxiv.org/abs/2504.07390, DOI:
   https://doi.org/10.1103/q172-8cmt. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07390.MomentOperator
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Multi-Qudit Subsystem Embeddings and Parallel Gate Layers

This file develops the multi-qudit subsystem embedding and tensor-product layer machinery
used throughout Yada, Suzuki, Mitsuhashi, and Yoshioka (`arXiv:2504.07390`), including the
key parallel-layer Loewner bounds in Appendix B (Eqs. `eq:R_odd_layer_ineq`,
`eq:R_even_layer_ineq`, and `eq:R_odd_ineq_prf`, `main.tex`
lines 415–432):

* `embedMat` and `embedUnitary`: embedding a local `k`-qudit operator/unitary on a subsystem
  specified by `e : κ ↪ S` into the global `S`-qudit space `(S → Fin d)`.
* `embedMeasure`: pushforward of a local unitary ensemble to the global unitary group.
* `momentOp_embedMeasure_reindex`: exact Kronecker factorization
  `M_{\mathrm{embed}(\nu)}^{(t)} \cong M_\nu^{(t)} \otimes \mathbb{1}` under the canonical
  subsystem-splitting basis equivalence `splitMomentEquiv`.
* `PlacedEnsemble`, `layerMeasure`, `layerHaarMeasure`: parallel layers of pairwise disjoint
  local ensembles (covering 2-qudit gates in single-layer, brickwork, and generic fixed-architecture
  circuits as well as `2\xi`-qudit patches in patchwork circuits).
* `momentOp_layerMeasure_mul_conjTranspose_le` and `layerResidual_mul_conjTranspose_le`:
  the parallel-layer Loewner upper bounds for `M_{\mathrm{layer}} M_{\mathrm{layer}}^\dagger`
  and `R_{\mathrm{layer}} R_{\mathrm{layer}}^\dagger` (and their adjoint counterparts).
-/

public section

open Matrix MeasureTheory
open scoped Kronecker MeasureTheory

namespace Papers.arxiv_2504_07390

section MatrixOrderHelpers

lemma reindex_mul_eq {n m : Type*} [Fintype n] [Fintype m] (e : n ≃ m)
    (A B : Matrix n n ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e.symm _ _ (fun k ↦ by simp)).symm

lemma reindex_conjTranspose_eq {n m : Type*} (e : n ≃ m) (A : Matrix n n ℂ) :
    Matrix.reindex e e Aᴴ = (Matrix.reindex e e A)ᴴ := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.conjTranspose_apply]

lemma reindex_one_eq {n m : Type*} [DecidableEq n] [DecidableEq m] (e : n ≃ m) :
    Matrix.reindex e e (1 : Matrix n n ℂ) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

lemma posSemidef_reindex {n m : Type*} (e : n ≃ m) {A : Matrix n n ℂ}
    (hA : open scoped ComplexOrder in A.PosSemidef) :
    open scoped ComplexOrder in (Matrix.reindex e e A).PosSemidef := by
  open scoped ComplexOrder in
  simpa [Matrix.reindex_apply] using hA.submatrix e.symm

lemma reindex_le_reindex {n m : Type*} (e : n ≃ m) {A B : Matrix n n ℂ}
    (hAB : open scoped MatrixOrder in A ≤ B) :
    open scoped MatrixOrder in
    Matrix.reindex e e A ≤ Matrix.reindex e e B := by
  open scoped MatrixOrder ComplexOrder in
  rw [Matrix.le_iff] at hAB ⊢
  have hsub : Matrix.reindex e e B - Matrix.reindex e e A = Matrix.reindex e e (B - A) := by
    ext i j; simp [Matrix.reindex_apply]
  rw [hsub]
  exact posSemidef_reindex e hAB

lemma le_of_reindex_le {n m : Type*} (e : n ≃ m) {A B : Matrix n n ℂ}
    (hAB : open scoped MatrixOrder in Matrix.reindex e e A ≤ Matrix.reindex e e B) :
    open scoped MatrixOrder in A ≤ B := by
  open scoped MatrixOrder in
  have h := reindex_le_reindex e.symm hAB
  simpa [Matrix.reindex_trans] using h

lemma kronecker_le_kronecker {n m : Type*} {A₁ B₁ : Matrix n n ℂ} {A₂ B₂ : Matrix m m ℂ}
    (hA₁ : open scoped MatrixOrder in 0 ≤ A₁)
    (hAB₁ : open scoped MatrixOrder in A₁ ≤ B₁)
    (hA₂ : open scoped MatrixOrder in 0 ≤ A₂)
    (hAB₂ : open scoped MatrixOrder in A₂ ≤ B₂) :
    open scoped MatrixOrder in
    A₁ ⊗ₖ A₂ ≤ B₁ ⊗ₖ B₂ := by
  open scoped MatrixOrder ComplexOrder in
  have hB₂ : 0 ≤ B₂ := le_trans hA₂ hAB₂
  rw [Matrix.le_iff] at hAB₁ hAB₂ ⊢
  have hdiff : B₁ ⊗ₖ B₂ - A₁ ⊗ₖ A₂ = (B₁ - A₁) ⊗ₖ B₂ + A₁ ⊗ₖ (B₂ - A₂) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kronecker_apply]
    ring
  rw [hdiff]
  exact (hAB₁.kronecker hB₂.posSemidef).add (hA₁.posSemidef.kronecker hAB₂)

/-- Key Kronecker step for Appendix B Eq. `eq:R_odd_ineq_prf`: if `A Aᴴ ≤ P_A + g^2 (1 - P_A)` and
`B Bᴴ ≤ P_B + g^2 (1 - P_B)` with `0 ≤ g ≤ 1` and star projections `P_A, P_B`, then
`(A ⊗ₖ B) (A ⊗ₖ B)ᴴ ≤ (P_A ⊗ₖ P_B) + g^2 (1 - P_A ⊗ₖ P_B)`. -/
lemma kronecker_mul_conjTranspose_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {A P_A : Matrix n n ℂ} {B P_B : Matrix m m ℂ} {g : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hPA : IsStarProjection P_A) (hPB : IsStarProjection P_B)
    (hA : open scoped MatrixOrder in A * Aᴴ ≤ P_A + ((g ^ 2 : ℝ) : ℂ) • (1 - P_A))
    (hB : open scoped MatrixOrder in B * Bᴴ ≤ P_B + ((g ^ 2 : ℝ) : ℂ) • (1 - P_B)) :
    open scoped MatrixOrder in
    (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ ≤
      P_A ⊗ₖ P_B + ((g ^ 2 : ℝ) : ℂ) • ((1 : Matrix n n ℂ) ⊗ₖ (1 : Matrix m m ℂ) - P_A ⊗ₖ P_B) := by
  open scoped MatrixOrder ComplexOrder in
  have hA0 : 0 ≤ A * Aᴴ := (Matrix.posSemidef_self_mul_conjTranspose A).nonneg
  have hB0 : 0 ≤ B * Bᴴ := (Matrix.posSemidef_self_mul_conjTranspose B).nonneg
  have hstep1 : (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ ≤
      (P_A + ((g ^ 2 : ℝ) : ℂ) • (1 - P_A)) ⊗ₖ (P_B + ((g ^ 2 : ℝ) : ℂ) • (1 - P_B)) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    exact kronecker_le_kronecker hA0 hA hB0 hB
  refine le_trans hstep1 ?_
  have hQA_psd : (1 - P_A).PosSemidef := by
    have hq := hPA.one_sub
    have hmul : (1 - P_A)ᴴ * (1 - P_A) = 1 - P_A := by
      rw [← Matrix.star_eq_conjTranspose, hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq]
    rw [← hmul]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hQB_psd : (1 - P_B).PosSemidef := by
    have hq := hPB.one_sub
    have hmul : (1 - P_B)ᴴ * (1 - P_B) = 1 - P_B := by
      rw [← Matrix.star_eq_conjTranspose, hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq]
    rw [← hmul]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  rw [Matrix.le_iff]
  have hdiff :
      P_A ⊗ₖ P_B + ((g ^ 2 : ℝ) : ℂ) • ((1 : Matrix n n ℂ) ⊗ₖ (1 : Matrix m m ℂ) - P_A ⊗ₖ P_B) -
        (P_A + ((g ^ 2 : ℝ) : ℂ) • (1 - P_A)) ⊗ₖ (P_B + ((g ^ 2 : ℝ) : ℂ) • (1 - P_B)) =
      ((g ^ 2 - g ^ 4 : ℝ) : ℂ) • ((1 - P_A) ⊗ₖ (1 - P_B)) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply,
      smul_eq_mul]
    push_cast
    ring
  rw [hdiff]
  have hg4 : 0 ≤ g ^ 2 - g ^ 4 := by
    have : g ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg g]
  exact (hQA_psd.kronecker hQB_psd).smul (by exact_mod_cast hg4)

end MatrixOrderHelpers

section SubsystemEquivs

variable {S κ : Type*} [DecidableEq S] [Fintype κ]

/-- The complementary set of sites `{x : S // x ∉ Finset.univ.image e}` for a subsystem embedding
`e : κ ↪ S`. Using `Finset.univ.image e` gives automatic `Fintype` and `DecidableEq` instances. -/
abbrev compSites (e : κ ↪ S) : Type _ :=
  {x : S // x ∉ Finset.univ.image e}

private lemma mem_image_iff_mem_range (e : κ ↪ S) (x : S) :
    x ∈ Finset.univ.image e ↔ x ∈ Set.range e := by
  simp [Set.mem_range]

/-- Canonical basis equivalence splitting `S → Fin d` into `(κ → Fin d) × (compSites e → Fin d)`
according to a subsystem embedding `e : κ ↪ S`. -/
noncomputable def splitSiteEquiv (e : κ ↪ S) (d : ℕ) :
    (S → Fin d) ≃ (κ → Fin d) × (compSites e → Fin d) :=
  (Equiv.piEquivPiSubtypeProd (· ∈ Finset.univ.image e) (fun _ ↦ Fin d)).trans
    ((Equiv.arrowCongr
      ((Equiv.ofInjective e e.injective).trans
        (Equiv.subtypeEquivRight fun x ↦ (mem_image_iff_mem_range e x).symm)).symm
      (Equiv.refl (Fin d))).prodCongr (Equiv.refl _))

lemma splitSiteEquiv_apply_fst (e : κ ↪ S) (d : ℕ) (x : S → Fin d) (k : κ) :
    (splitSiteEquiv e d x).1 k = x (e k) := by
  simp [splitSiteEquiv]

lemma splitSiteEquiv_apply_snd (e : κ ↪ S) (d : ℕ) (x : S → Fin d) (y : compSites e) :
    (splitSiteEquiv e d x).2 y = x y.1 := by
  simp [splitSiteEquiv]

/-- Canonical basis equivalence splitting the `t`-th moment index type
`((Fin t → (S → Fin d)) × (Fin t → (S → Fin d)))` into the product of the local moment index type
on `κ` and the complementary moment index type on `compSites e`. -/
noncomputable def splitMomentEquiv (e : κ ↪ S) (d t : ℕ) :
    ((Fin t → (S → Fin d)) × (Fin t → (S → Fin d))) ≃
      (((Fin t → (κ → Fin d)) × (Fin t → (κ → Fin d))) ×
        ((Fin t → (compSites e → Fin d)) × (Fin t → (compSites e → Fin d)))) where
  toFun p :=
    ((fun j ↦ (splitSiteEquiv e d (p.1 j)).1, fun j ↦ (splitSiteEquiv e d (p.2 j)).1),
     (fun j ↦ (splitSiteEquiv e d (p.1 j)).2, fun j ↦ (splitSiteEquiv e d (p.2 j)).2))
  invFun q :=
    (fun j ↦ (splitSiteEquiv e d).symm (q.1.1 j, q.2.1 j),
     fun j ↦ (splitSiteEquiv e d).symm (q.1.2 j, q.2.2 j))
  left_inv p := by
    ext j s <;> simp
  right_inv q := by
    rcases q with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    ext j s <;> simp

lemma splitMomentEquiv_apply_fst_fst (e : κ ↪ S) (d t : ℕ)
    (p : (Fin t → (S → Fin d)) × (Fin t → (S → Fin d))) (j : Fin t) (k : κ) :
    (splitMomentEquiv e d t p).1.1 j k = p.1 j (e k) := by
  simp [splitMomentEquiv, splitSiteEquiv_apply_fst]

lemma splitMomentEquiv_apply_fst_snd (e : κ ↪ S) (d t : ℕ)
    (p : (Fin t → (S → Fin d)) × (Fin t → (S → Fin d))) (j : Fin t) (k : κ) :
    (splitMomentEquiv e d t p).1.2 j k = p.2 j (e k) := by
  simp [splitMomentEquiv, splitSiteEquiv_apply_fst]

lemma splitMomentEquiv_apply_snd_fst (e : κ ↪ S) (d t : ℕ)
    (p : (Fin t → (S → Fin d)) × (Fin t → (S → Fin d))) (j : Fin t) (y : compSites e) :
    (splitMomentEquiv e d t p).2.1 j y = p.1 j y.1 := by
  simp [splitMomentEquiv, splitSiteEquiv_apply_snd]

lemma splitMomentEquiv_apply_snd_snd (e : κ ↪ S) (d t : ℕ)
    (p : (Fin t → (S → Fin d)) × (Fin t → (S → Fin d))) (j : Fin t) (y : compSites e) :
    (splitMomentEquiv e d t p).2.2 j y = p.2 j y.1 := by
  simp [splitMomentEquiv, splitSiteEquiv_apply_snd]

/-- Restrict a disjoint embedding `e₂ : κ₂ ↪ S` (`Disjoint (Set.range e₁) (Set.range e₂)`) to an
embedding into `compSites e₁`. -/
def restrictDisjointEmb {κ₁ κ₂ : Type*} [Fintype κ₁] (e₁ : κ₁ ↪ S) (e₂ : κ₂ ↪ S)
    (hdisj : Disjoint (Set.range e₁) (Set.range e₂)) :
    κ₂ ↪ compSites e₁ where
  toFun k := ⟨e₂ k, fun hmem ↦
    Set.disjoint_left.mp hdisj ((mem_image_iff_mem_range e₁ _).mp hmem) (Set.mem_range_self k)⟩
  inj' _ _ hab := e₂.injective (congrArg Subtype.val hab)

end SubsystemEquivs

section SubsystemEmbedding

variable {S κ : Type*} [Fintype S] [DecidableEq S] [Fintype κ]

/-- Embed a local matrix `U` on subsystem `κ` into the global `S`-qudit system by acting as
`U` on `e` and the identity on `compSites e`. -/
noncomputable def embedMat (e : κ ↪ S) {d : ℕ}
    (U : Matrix (κ → Fin d) (κ → Fin d) ℂ) :
    Matrix (S → Fin d) (S → Fin d) ℂ :=
  Matrix.reindex (splitSiteEquiv e d).symm (splitSiteEquiv e d).symm
    (U ⊗ₖ (1 : Matrix (compSites e → Fin d) (compSites e → Fin d) ℂ))

lemma embedMat_reindex (e : κ ↪ S) {d : ℕ} (U : Matrix (κ → Fin d) (κ → Fin d) ℂ) :
    Matrix.reindex (splitSiteEquiv e d) (splitSiteEquiv e d) (embedMat e U) =
      U ⊗ₖ (1 : Matrix (compSites e → Fin d) (compSites e → Fin d) ℂ) := by
  simp [embedMat]

lemma embedMat_apply (e : κ ↪ S) {d : ℕ} (U : Matrix (κ → Fin d) (κ → Fin d) ℂ)
    (x y : S → Fin d) :
    embedMat e U x y =
      U (fun k ↦ x (e k)) (fun k ↦ y (e k)) *
        (1 : Matrix (compSites e → Fin d) (compSites e → Fin d) ℂ)
          (fun z ↦ x z.1) (fun z ↦ y z.1) := by
  simp only [embedMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  change U (splitSiteEquiv e d x).1 (splitSiteEquiv e d y).1 *
      (1 : Matrix (compSites e → Fin d) (compSites e → Fin d) ℂ)
        (splitSiteEquiv e d x).2 (splitSiteEquiv e d y).2 = _
  have h1x : (splitSiteEquiv e d x).1 = fun k ↦ x (e k) := funext (splitSiteEquiv_apply_fst e d x)
  have h1y : (splitSiteEquiv e d y).1 = fun k ↦ y (e k) := funext (splitSiteEquiv_apply_fst e d y)
  have h2x : (splitSiteEquiv e d x).2 = fun z ↦ x z.1 := funext (splitSiteEquiv_apply_snd e d x)
  have h2y : (splitSiteEquiv e d y).2 = fun z ↦ y z.1 := funext (splitSiteEquiv_apply_snd e d y)
  rw [h1x, h1y, h2x, h2y]

lemma embedMat_one (e : κ ↪ S) (d : ℕ) :
    embedMat e (1 : Matrix (κ → Fin d) (κ → Fin d) ℂ) = 1 := by
  classical
  simp only [embedMat, Matrix.one_kronecker_one]
  exact reindex_one_eq (splitSiteEquiv e d).symm

lemma embedMat_mul [DecidableEq κ] (e : κ ↪ S) {d : ℕ}
    (U V : Matrix (κ → Fin d) (κ → Fin d) ℂ) :
    embedMat e (U * V) = embedMat e U * embedMat e V := by
  simp only [embedMat, ← reindex_mul_eq, ← Matrix.mul_kronecker_mul, mul_one]

lemma embedMat_conjTranspose (e : κ ↪ S) {d : ℕ} (U : Matrix (κ → Fin d) (κ → Fin d) ℂ) :
    embedMat e Uᴴ = (embedMat e U)ᴴ := by
  simp only [embedMat, ← reindex_conjTranspose_eq, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

lemma embedMat_mem_unitaryGroup [DecidableEq κ] (e : κ ↪ S) {d : ℕ}
    {U : Matrix (κ → Fin d) (κ → Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (κ → Fin d) ℂ) :
    embedMat e U ∈ Matrix.unitaryGroup (S → Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
  rw [Matrix.star_eq_conjTranspose] at hU ⊢
  rw [← embedMat_conjTranspose, ← embedMat_mul, hU, embedMat_one]

@[fun_prop]
lemma continuous_embedMat (e : κ ↪ S) (d : ℕ) :
    Continuous (fun U : Matrix (κ → Fin d) (κ → Fin d) ℂ ↦ embedMat e U) := by
  refine continuous_matrix fun x y ↦ ?_
  simp only [embedMat_apply]
  fun_prop

/-- Group homomorphism embedding local unitaries on `κ` into global unitaries on `S`. -/
noncomputable def embedUnitary [DecidableEq κ] (e : κ ↪ S) (d : ℕ) :
    Matrix.unitaryGroup (κ → Fin d) ℂ →* Matrix.unitaryGroup (S → Fin d) ℂ where
  toFun U := ⟨embedMat e (U : Matrix (κ → Fin d) (κ → Fin d) ℂ),
    embedMat_mem_unitaryGroup e U.2⟩
  map_one' := Subtype.ext (embedMat_one e d)
  map_mul' U V := Subtype.ext (embedMat_mul e U.1 V.1)

@[fun_prop]
lemma continuous_embedUnitary [DecidableEq κ] (e : κ ↪ S) (d : ℕ) :
    Continuous (embedUnitary e d) :=
  continuous_induced_rng.mpr ((continuous_embedMat e d).comp continuous_subtype_val)

@[fun_prop]
lemma measurable_embedUnitary [DecidableEq κ] (e : κ ↪ S) (d : ℕ) :
    Measurable (embedUnitary e d) :=
  (continuous_embedUnitary e d).measurable

/-- Pushforward of a local unitary ensemble `\nu` on subsystem `e : κ ↪ S` to the global unitary
group on `S`. -/
noncomputable def embedMeasure [DecidableEq κ] (e : κ ↪ S) {d : ℕ}
    (ν : Measure (Matrix.unitaryGroup (κ → Fin d) ℂ)) :
    Measure (Matrix.unitaryGroup (S → Fin d) ℂ) :=
  ν.map (embedUnitary e d)

lemma isProbabilityMeasure_embedMeasure [DecidableEq κ] (e : κ ↪ S) {d : ℕ}
    (ν : Measure (Matrix.unitaryGroup (κ → Fin d) ℂ)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (embedMeasure e ν) :=
  ⟨by rw [embedMeasure, Measure.map_apply (measurable_embedUnitary e d) MeasurableSet.univ]; simp⟩

/-- Moment kernel factorization for an embedded local operator: under `splitMomentEquiv e d t`,
`momentKernel (embedMat e U) t` is literally `momentKernel U t ⊗ₖ 1`. -/
lemma momentKernel_embedMat_reindex (e : κ ↪ S) {d : ℕ}
    (U : Matrix (κ → Fin d) (κ → Fin d) ℂ) (t : ℕ) :
    Matrix.reindex (splitMomentEquiv e d t) (splitMomentEquiv e d t)
        (momentKernel (embedMat e U) t) =
      momentKernel U t ⊗ₖ
        (1 : Matrix ((Fin t → (compSites e → Fin d)) × (Fin t → (compSites e → Fin d)))
          ((Fin t → (compSites e → Fin d)) × (Fin t → (compSites e → Fin d))) ℂ) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, momentKernel_apply,
    Matrix.kronecker_apply]
  have hp1 : ∀ j, (fun k ↦ ((splitMomentEquiv e d t).symm (p1, p2)).1 j (e k)) = p1.1 j :=
    fun j ↦ funext fun k ↦ by
      have h := splitMomentEquiv_apply_fst_fst e d t ((splitMomentEquiv e d t).symm (p1, p2)) j k
      simpa using h.symm
  have hp2 : ∀ j, (fun k ↦ ((splitMomentEquiv e d t).symm (p1, p2)).2 j (e k)) = p1.2 j :=
    fun j ↦ funext fun k ↦ by
      have h := splitMomentEquiv_apply_fst_snd e d t ((splitMomentEquiv e d t).symm (p1, p2)) j k
      simpa using h.symm
  have hq1 : ∀ j, (fun k ↦ ((splitMomentEquiv e d t).symm (q1, q2)).1 j (e k)) = q1.1 j :=
    fun j ↦ funext fun k ↦ by
      have h := splitMomentEquiv_apply_fst_fst e d t ((splitMomentEquiv e d t).symm (q1, q2)) j k
      simpa using h.symm
  have hq2 : ∀ j, (fun k ↦ ((splitMomentEquiv e d t).symm (q1, q2)).2 j (e k)) = q1.2 j :=
    fun j ↦ funext fun k ↦ by
      have h := splitMomentEquiv_apply_fst_snd e d t ((splitMomentEquiv e d t).symm (q1, q2)) j k
      simpa using h.symm
  have hp1c : ∀ j, (fun y : compSites e ↦ ((splitMomentEquiv e d t).symm (p1, p2)).1 j y.1) =
      p2.1 j := fun j ↦ funext fun y ↦ by
    have h := splitMomentEquiv_apply_snd_fst e d t ((splitMomentEquiv e d t).symm (p1, p2)) j y
    simpa using h.symm
  have hp2c : ∀ j, (fun y : compSites e ↦ ((splitMomentEquiv e d t).symm (p1, p2)).2 j y.1) =
      p2.2 j := fun j ↦ funext fun y ↦ by
    have h := splitMomentEquiv_apply_snd_snd e d t ((splitMomentEquiv e d t).symm (p1, p2)) j y
    simpa using h.symm
  have hq1c : ∀ j, (fun y : compSites e ↦ ((splitMomentEquiv e d t).symm (q1, q2)).1 j y.1) =
      q2.1 j := fun j ↦ funext fun y ↦ by
    have h := splitMomentEquiv_apply_snd_fst e d t ((splitMomentEquiv e d t).symm (q1, q2)) j y
    simpa using h.symm
  have hq2c : ∀ j, (fun y : compSites e ↦ ((splitMomentEquiv e d t).symm (q1, q2)).2 j y.1) =
      q2.2 j := fun j ↦ funext fun y ↦ by
    have h := splitMomentEquiv_apply_snd_snd e d t ((splitMomentEquiv e d t).symm (q1, q2)) j y
    simpa using h.symm
  have hprod1 :
      (∏ j : Fin t, embedMat e U (((splitMomentEquiv e d t).symm (p1, p2)).1 j)
        (((splitMomentEquiv e d t).symm (q1, q2)).1 j)) =
      (∏ j : Fin t, U (p1.1 j) (q1.1 j)) *
        (∏ j : Fin t, (1 : Matrix (compSites e → Fin d) (compSites e → Fin d) ℂ)
          (p2.1 j) (q2.1 j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [embedMat_apply, hp1 j, hq1 j, hp1c j, hq1c j]
  have hprod2 :
      (∏ j : Fin t, embedMat e U (((splitMomentEquiv e d t).symm (p1, p2)).2 j)
        (((splitMomentEquiv e d t).symm (q1, q2)).2 j)) =
      (∏ j : Fin t, U (p1.2 j) (q1.2 j)) *
        (∏ j : Fin t, (1 : Matrix (compSites e → Fin d) (compSites e → Fin d) ℂ)
          (p2.2 j) (q2.2 j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [embedMat_apply, hp2 j, hq2 j, hp2c j, hq2c j]
  rw [hprod1, hprod2]
  have hId1 :
      (∏ j : Fin t, (1 : Matrix (compSites e → Fin d) (compSites e → Fin d) ℂ) (p2.1 j) (q2.1 j)) =
      (1 : Matrix (Fin t → compSites e → Fin d) (Fin t → compSites e → Fin d) ℂ) p2.1 q2.1 := by
    simpa [Matrix.piKronecker_apply] using
      congrFun (congrFun (Matrix.piKronecker_one (α := fun _ : Fin t ↦ compSites e → Fin d)
        (R := ℂ)) p2.1) q2.1
  have hId2 :
      (∏ j : Fin t, (1 : Matrix (compSites e → Fin d) (compSites e → Fin d) ℂ) (p2.2 j) (q2.2 j)) =
      (1 : Matrix (Fin t → compSites e → Fin d) (Fin t → compSites e → Fin d) ℂ) p2.2 q2.2 := by
    simpa [Matrix.piKronecker_apply] using
      congrFun (congrFun (Matrix.piKronecker_one (α := fun _ : Fin t ↦ compSites e → Fin d)
        (R := ℂ)) p2.2) q2.2
  rw [hId1, hId2, star_mul']
  have h1pair :
      (1 : Matrix (Fin t → compSites e → Fin d) (Fin t → compSites e → Fin d) ℂ) p2.1 q2.1 *
        star ((1 : Matrix (Fin t → compSites e → Fin d) (Fin t → compSites e → Fin d) ℂ)
          p2.2 q2.2) =
      (1 : Matrix ((Fin t → compSites e → Fin d) × (Fin t → compSites e → Fin d))
        ((Fin t → compSites e → Fin d) × (Fin t → compSites e → Fin d)) ℂ) p2 q2 := by
    by_cases h : p2 = q2
    · subst h; simp
    · rw [Matrix.one_apply_ne h]
      by_cases h1 : p2.1 = q2.1
      · have h2 : p2.2 ≠ q2.2 := fun h2 ↦ h (Prod.ext h1 h2)
        simp [Matrix.one_apply_ne h2]
      · simp [Matrix.one_apply_ne h1]
  rw [← h1pair]
  ring

/-- Moment operator factorization for an embedded local ensemble:
`M_{\mathrm{embed}(\nu)}^{(t)} \cong M_\nu^{(t)} \otimes \mathbb{1}`. -/
lemma momentOp_embedMeasure_reindex [DecidableEq κ] (e : κ ↪ S) {d : ℕ}
    (ν : Measure (Matrix.unitaryGroup (κ → Fin d) ℂ)) (t : ℕ) :
    Matrix.reindex (splitMomentEquiv e d t) (splitMomentEquiv e d t)
        (momentOp (embedMeasure e ν) t) =
      momentOp ν t ⊗ₖ
        (1 : Matrix ((Fin t → (compSites e → Fin d)) × (Fin t → (compSites e → Fin d)))
          ((Fin t → (compSites e → Fin d)) × (Fin t → (compSites e → Fin d))) ℂ) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, momentOp_apply,
    Matrix.kronecker_apply, embedMeasure]
  have hcont : Continuous (fun U : Matrix.unitaryGroup (S → Fin d) ℂ ↦
      momentKernel (U : Matrix (S → Fin d) (S → Fin d) ℂ) t
        ((splitMomentEquiv e d t).symm (p1, p2)) ((splitMomentEquiv e d t).symm (q1, q2))) :=
    (((continuous_apply _).comp (continuous_apply _)).comp (continuous_momentKernel_unitary t))
  rw [integral_map (measurable_embedUnitary e d).aemeasurable hcont.aestronglyMeasurable]
  have hpt : ∀ U : Matrix.unitaryGroup (κ → Fin d) ℂ,
      momentKernel ((embedUnitary e d U : Matrix.unitaryGroup (S → Fin d) ℂ) :
          Matrix (S → Fin d) (S → Fin d) ℂ) t
        ((splitMomentEquiv e d t).symm (p1, p2)) ((splitMomentEquiv e d t).symm (q1, q2)) =
      momentKernel (U : Matrix (κ → Fin d) (κ → Fin d) ℂ) t p1 q1 *
        (1 : Matrix ((Fin t → compSites e → Fin d) × (Fin t → compSites e → Fin d))
          ((Fin t → compSites e → Fin d) × (Fin t → compSites e → Fin d)) ℂ) p2 q2 := by
    intro U
    have h := congrFun (congrFun (momentKernel_embedMat_reindex e U.1 t) (p1, p2)) (q1, q2)
    simpa [embedUnitary, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kronecker_apply]
      using h
  simp_rw [hpt]
  exact integral_mul_const _ _

end SubsystemEmbedding

section DisjointEmbeddings

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- An operator embedded on a disjoint subsystem `e₂` factors as `1 ⊗ₖ embedMat e₂' V` under
`splitMomentEquiv e₁ d t`. -/
lemma momentKernel_embedMat_disjoint_reindex {κ₁ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂]
    (e₁ : κ₁ ↪ S) (e₂ : κ₂ ↪ S) (hdisj : Disjoint (Set.range e₁) (Set.range e₂))
    {d : ℕ} (V : Matrix (κ₂ → Fin d) (κ₂ → Fin d) ℂ) (t : ℕ) :
    Matrix.reindex (splitMomentEquiv e₁ d t) (splitMomentEquiv e₁ d t)
        (momentKernel (embedMat e₂ V) t) =
      (1 : Matrix ((Fin t → (κ₁ → Fin d)) × (Fin t → (κ₁ → Fin d)))
          ((Fin t → (κ₁ → Fin d)) × (Fin t → (κ₁ → Fin d))) ℂ) ⊗ₖ
        momentKernel (embedMat (restrictDisjointEmb e₁ e₂ hdisj) V) t := by
  classical
  let e₂' := restrictDisjointEmb e₁ e₂ hdisj
  have hmat : ∀ x y : S → Fin d,
      embedMat e₂ V x y =
        (1 : Matrix (κ₁ → Fin d) (κ₁ → Fin d) ℂ) (fun k ↦ x (e₁ k)) (fun k ↦ y (e₁ k)) *
          embedMat e₂' V (fun z : compSites e₁ ↦ x z.1) (fun z : compSites e₁ ↦ y z.1) := by
    intro x y
    rw [embedMat_apply e₂ V x y, embedMat_apply e₂' V]
    have hV : V (fun k ↦ x (e₂ k)) (fun k ↦ y (e₂ k)) =
        V (fun k ↦ x (e₂' k).1) (fun k ↦ y (e₂' k).1) := rfl
    rw [hV]
    by_cases hcomp : (fun z : compSites e₂ ↦ x z.1) = (fun z : compSites e₂ ↦ y z.1)
    · have h1 : (fun k : κ₁ ↦ x (e₁ k)) = (fun k : κ₁ ↦ y (e₁ k)) := by
        funext k
        have hnot : e₁ k ∉ Finset.univ.image e₂ := fun hm ↦
          Set.disjoint_left.mp hdisj (Set.mem_range_self k) ((mem_image_iff_mem_range e₂ _).mp hm)
        exact congrFun hcomp ⟨e₁ k, hnot⟩
      have h2 : (fun z : compSites e₂' ↦ x z.1.1) = (fun z : compSites e₂' ↦ y z.1.1) := by
        funext z
        have hnot : z.1.1 ∉ Finset.univ.image e₂ := by
          intro hm
          obtain ⟨k, hk⟩ := (mem_image_iff_mem_range e₂ _).mp hm
          exact z.2 ((mem_image_iff_mem_range e₂' _).mpr ⟨k, Subtype.ext hk⟩)
        exact congrFun hcomp ⟨z.1.1, hnot⟩
      rw [hcomp, h1, h2, Matrix.one_apply_eq, Matrix.one_apply_eq, Matrix.one_apply_eq,
        mul_one, one_mul]
    · have hne_either :
          (fun k : κ₁ ↦ x (e₁ k)) ≠ (fun k : κ₁ ↦ y (e₁ k)) ∨
          (fun z : compSites e₂' ↦ x z.1.1) ≠ (fun z : compSites e₂' ↦ y z.1.1) := by
        by_contra hboth
        push Not at hboth
        apply hcomp
        funext ⟨s, hs⟩
        by_cases hs1 : s ∈ Finset.univ.image e₁
        · obtain ⟨k, rfl⟩ := (mem_image_iff_mem_range e₁ _).mp hs1
          exact congrFun hboth.1 k
        · have hs2' : (⟨s, hs1⟩ : compSites e₁) ∉ Finset.univ.image e₂' := by
            intro hm
            obtain ⟨k, hk⟩ := (mem_image_iff_mem_range e₂' _).mp hm
            exact hs ((mem_image_iff_mem_range e₂ _).mpr ⟨k, congrArg Subtype.val hk⟩)
          exact congrFun hboth.2 ⟨⟨s, hs1⟩, hs2'⟩
      rw [Matrix.one_apply_ne hcomp, mul_zero]
      rcases hne_either with h1 | h2
      · rw [Matrix.one_apply_ne h1, zero_mul]
      · rw [Matrix.one_apply_ne h2, mul_zero, mul_zero]
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, momentKernel_apply,
    Matrix.kronecker_apply]
  have hp1 : ∀ j, (fun k ↦ ((splitMomentEquiv e₁ d t).symm (p1, p2)).1 j (e₁ k)) = p1.1 j :=
    fun j ↦ funext fun k ↦ by
      have h := splitMomentEquiv_apply_fst_fst e₁ d t ((splitMomentEquiv e₁ d t).symm (p1, p2)) j k
      simpa using h.symm
  have hp2 : ∀ j, (fun k ↦ ((splitMomentEquiv e₁ d t).symm (p1, p2)).2 j (e₁ k)) = p1.2 j :=
    fun j ↦ funext fun k ↦ by
      have h := splitMomentEquiv_apply_fst_snd e₁ d t ((splitMomentEquiv e₁ d t).symm (p1, p2)) j k
      simpa using h.symm
  have hq1 : ∀ j, (fun k ↦ ((splitMomentEquiv e₁ d t).symm (q1, q2)).1 j (e₁ k)) = q1.1 j :=
    fun j ↦ funext fun k ↦ by
      have h := splitMomentEquiv_apply_fst_fst e₁ d t ((splitMomentEquiv e₁ d t).symm (q1, q2)) j k
      simpa using h.symm
  have hq2 : ∀ j, (fun k ↦ ((splitMomentEquiv e₁ d t).symm (q1, q2)).2 j (e₁ k)) = q1.2 j :=
    fun j ↦ funext fun k ↦ by
      have h := splitMomentEquiv_apply_fst_snd e₁ d t ((splitMomentEquiv e₁ d t).symm (q1, q2)) j k
      simpa using h.symm
  have hp1c : ∀ j, (fun y : compSites e₁ ↦ ((splitMomentEquiv e₁ d t).symm (p1, p2)).1 j y.1) =
      p2.1 j := fun j ↦ funext fun y ↦ by
    have h := splitMomentEquiv_apply_snd_fst e₁ d t ((splitMomentEquiv e₁ d t).symm (p1, p2)) j y
    simpa using h.symm
  have hp2c : ∀ j, (fun y : compSites e₁ ↦ ((splitMomentEquiv e₁ d t).symm (p1, p2)).2 j y.1) =
      p2.2 j := fun j ↦ funext fun y ↦ by
    have h := splitMomentEquiv_apply_snd_snd e₁ d t ((splitMomentEquiv e₁ d t).symm (p1, p2)) j y
    simpa using h.symm
  have hq1c : ∀ j, (fun y : compSites e₁ ↦ ((splitMomentEquiv e₁ d t).symm (q1, q2)).1 j y.1) =
      q2.1 j := fun j ↦ funext fun y ↦ by
    have h := splitMomentEquiv_apply_snd_fst e₁ d t ((splitMomentEquiv e₁ d t).symm (q1, q2)) j y
    simpa using h.symm
  have hq2c : ∀ j, (fun y : compSites e₁ ↦ ((splitMomentEquiv e₁ d t).symm (q1, q2)).2 j y.1) =
      q2.2 j := fun j ↦ funext fun y ↦ by
    have h := splitMomentEquiv_apply_snd_snd e₁ d t ((splitMomentEquiv e₁ d t).symm (q1, q2)) j y
    simpa using h.symm
  have hprod1 :
      (∏ j : Fin t, embedMat e₂ V (((splitMomentEquiv e₁ d t).symm (p1, p2)).1 j)
        (((splitMomentEquiv e₁ d t).symm (q1, q2)).1 j)) =
      (∏ j : Fin t, (1 : Matrix (κ₁ → Fin d) (κ₁ → Fin d) ℂ) (p1.1 j) (q1.1 j)) *
        (∏ j : Fin t, embedMat e₂' V (p2.1 j) (q2.1 j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hmat, hp1 j, hq1 j, hp1c j, hq1c j]
  have hprod2 :
      (∏ j : Fin t, embedMat e₂ V (((splitMomentEquiv e₁ d t).symm (p1, p2)).2 j)
        (((splitMomentEquiv e₁ d t).symm (q1, q2)).2 j)) =
      (∏ j : Fin t, (1 : Matrix (κ₁ → Fin d) (κ₁ → Fin d) ℂ) (p1.2 j) (q1.2 j)) *
        (∏ j : Fin t, embedMat e₂' V (p2.2 j) (q2.2 j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hmat, hp2 j, hq2 j, hp2c j, hq2c j]
  rw [hprod1, hprod2, star_mul']
  have hI1 : (∏ j : Fin t, (1 : Matrix (κ₁ → Fin d) (κ₁ → Fin d) ℂ) (p1.1 j) (q1.1 j)) =
      (1 : Matrix (Fin t → κ₁ → Fin d) (Fin t → κ₁ → Fin d) ℂ) p1.1 q1.1 := by
    simpa [Matrix.piKronecker_apply] using
      congrFun (congrFun (Matrix.piKronecker_one (α := fun _ : Fin t ↦ κ₁ → Fin d)
        (R := ℂ)) p1.1) q1.1
  have hI2 : (∏ j : Fin t, (1 : Matrix (κ₁ → Fin d) (κ₁ → Fin d) ℂ) (p1.2 j) (q1.2 j)) =
      (1 : Matrix (Fin t → κ₁ → Fin d) (Fin t → κ₁ → Fin d) ℂ) p1.2 q1.2 := by
    simpa [Matrix.piKronecker_apply] using
      congrFun (congrFun (Matrix.piKronecker_one (α := fun _ : Fin t ↦ κ₁ → Fin d)
        (R := ℂ)) p1.2) q1.2
  rw [hI1, hI2]
  have h1pair :
      (1 : Matrix (Fin t → κ₁ → Fin d) (Fin t → κ₁ → Fin d) ℂ) p1.1 q1.1 *
        star ((1 : Matrix (Fin t → κ₁ → Fin d) (Fin t → κ₁ → Fin d) ℂ) p1.2 q1.2) =
      (1 : Matrix ((Fin t → κ₁ → Fin d) × (Fin t → κ₁ → Fin d))
        ((Fin t → κ₁ → Fin d) × (Fin t → κ₁ → Fin d)) ℂ) p1 q1 := by
    by_cases h : p1 = q1
    · subst h; simp
    · rw [Matrix.one_apply_ne h]
      by_cases h1 : p1.1 = q1.1
      · have h2 : p1.2 ≠ q1.2 := fun h2 ↦ h (Prod.ext h1 h2)
        simp [Matrix.one_apply_ne h2]
      · simp [Matrix.one_apply_ne h1]
  rw [← h1pair]
  ring

/-- Moment operator of a disjoint embedded ensemble factors as `1 ⊗ₖ momentOp (embedMeasure e₂' ν)`
under `splitMomentEquiv e₁ d t`. -/
lemma momentOp_embedMeasure_disjoint_reindex {κ₁ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (e₁ : κ₁ ↪ S) (e₂ : κ₂ ↪ S) (hdisj : Disjoint (Set.range e₁) (Set.range e₂))
    {d : ℕ} (ν : Measure (Matrix.unitaryGroup (κ₂ → Fin d) ℂ)) (t : ℕ) :
    Matrix.reindex (splitMomentEquiv e₁ d t) (splitMomentEquiv e₁ d t)
        (momentOp (embedMeasure e₂ ν) t) =
      (1 : Matrix ((Fin t → (κ₁ → Fin d)) × (Fin t → (κ₁ → Fin d)))
          ((Fin t → (κ₁ → Fin d)) × (Fin t → (κ₁ → Fin d))) ℂ) ⊗ₖ
        momentOp (embedMeasure (restrictDisjointEmb e₁ e₂ hdisj) ν) t := by
  classical
  let e₂' := restrictDisjointEmb e₁ e₂ hdisj
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, momentOp_apply,
    Matrix.kronecker_apply, embedMeasure]
  have hcont1 : Continuous (fun U : Matrix.unitaryGroup (S → Fin d) ℂ ↦
      momentKernel (U : Matrix (S → Fin d) (S → Fin d) ℂ) t
        ((splitMomentEquiv e₁ d t).symm (p1, p2)) ((splitMomentEquiv e₁ d t).symm (q1, q2))) :=
    (((continuous_apply _).comp (continuous_apply _)).comp (continuous_momentKernel_unitary t))
  have hcont2 : Continuous (fun U : Matrix.unitaryGroup (compSites e₁ → Fin d) ℂ ↦
      momentKernel (U : Matrix (compSites e₁ → Fin d) (compSites e₁ → Fin d) ℂ) t p2 q2) :=
    (((continuous_apply q2).comp (continuous_apply p2)).comp (continuous_momentKernel_unitary t))
  rw [integral_map (measurable_embedUnitary e₂ d).aemeasurable hcont1.aestronglyMeasurable,
    integral_map (measurable_embedUnitary e₂' d).aemeasurable hcont2.aestronglyMeasurable]
  have hpt : ∀ U : Matrix.unitaryGroup (κ₂ → Fin d) ℂ,
      momentKernel ((embedUnitary e₂ d U : Matrix.unitaryGroup (S → Fin d) ℂ) :
          Matrix (S → Fin d) (S → Fin d) ℂ) t
        ((splitMomentEquiv e₁ d t).symm (p1, p2)) ((splitMomentEquiv e₁ d t).symm (q1, q2)) =
      (1 : Matrix ((Fin t → κ₁ → Fin d) × (Fin t → κ₁ → Fin d))
          ((Fin t → κ₁ → Fin d) × (Fin t → κ₁ → Fin d)) ℂ) p1 q1 *
        momentKernel ((embedUnitary e₂' d U : Matrix.unitaryGroup (compSites e₁ → Fin d) ℂ) :
          Matrix (compSites e₁ → Fin d) (compSites e₁ → Fin d) ℂ) t p2 q2 := by
    intro U
    have h := congrFun (congrFun (momentKernel_embedMat_disjoint_reindex e₁ e₂ hdisj U.1 t)
      (p1, p2)) (q1, q2)
    simpa [embedUnitary, e₂', Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kronecker_apply]
      using h
  simp_rw [hpt]
  exact integral_const_mul _ _

end DisjointEmbeddings

section ParallelLayers

/-- A local `k`-qudit unitary ensemble placed on a subsystem `emb : Fin k ↪ S` of an `S`-qudit
system with local dimension `d`. -/
@[ext]
structure PlacedEnsemble (S : Type*) (d k : ℕ) where
  /-- Injective placement of the `k` local qudits into the global site set `S`. -/
  emb : Fin k ↪ S
  /-- Local unitary ensemble on the `k`-qudit subsystem `U(d^k)`. -/
  dist : Measure (Matrix.unitaryGroup (Fin k → Fin d) ℂ)

/-- Replace a placed local ensemble by the Haar probability measure on the same subsystem. -/
noncomputable def PlacedEnsemble.toHaar {S : Type*} {d k : ℕ}
    (g : PlacedEnsemble S d k) : PlacedEnsemble S d k :=
  ⟨g.emb, haarProbUnitary (Fin k → Fin d)⟩

/-- A list of placed ensembles forms a valid parallel layer if their supports are pairwise
disjoint. -/
def PairwiseDisjointLayer {S : Type*} {d k : ℕ} (layer : List (PlacedEnsemble S d k)) : Prop :=
  layer.Pairwise fun g₁ g₂ ↦ Disjoint (Set.range g₁.emb) (Set.range g₂.emb)

lemma pairwiseDisjointLayer_iff {S : Type*} {d k : ℕ} (layer : List (PlacedEnsemble S d k)) :
    PairwiseDisjointLayer layer ↔
      layer.Pairwise fun g₁ g₂ ↦ Disjoint (Set.range g₁.emb) (Set.range g₂.emb) :=
  Iff.rfl

/-- A layer is well-formed (probabilistic) if every placed gate carries a probability measure. -/
def IsProbLayer {S : Type*} {d k : ℕ} (layer : List (PlacedEnsemble S d k)) : Prop :=
  ∀ g ∈ layer, IsProbabilityMeasure g.dist

lemma isProbLayer_iff {S : Type*} {d k : ℕ} (layer : List (PlacedEnsemble S d k)) :
    IsProbLayer layer ↔ ∀ g ∈ layer, IsProbabilityMeasure g.dist :=
  Iff.rfl

/-- Global unitary ensemble of a parallel layer, defined as the convolution of the embedded
local ensembles (independent of ordering when the gates are pairwise disjoint). -/
noncomputable def layerMeasure {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (layer : List (PlacedEnsemble S d k)) :
    Measure (Matrix.unitaryGroup (S → Fin d) ℂ) :=
  listMconv (layer.map fun g ↦ embedMeasure g.emb g.dist)

lemma layerMeasure_eq {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (layer : List (PlacedEnsemble S d k)) :
    layerMeasure layer = listMconv (layer.map fun g ↦ embedMeasure g.emb g.dist) := by
  rfl

/-- Haar counterpart of a parallel layer, replacing every local gate ensemble with the local
Haar probability measure. -/
noncomputable def layerHaarMeasure {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (layer : List (PlacedEnsemble S d k)) :
    Measure (Matrix.unitaryGroup (S → Fin d) ℂ) :=
  layerMeasure (layer.map PlacedEnsemble.toHaar)

lemma layerHaarMeasure_eq {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (layer : List (PlacedEnsemble S d k)) :
    layerHaarMeasure layer =
      listMconv (layer.map fun g ↦ embedMeasure g.emb (haarProbUnitary (Fin k → Fin d))) := by
  simp [layerHaarMeasure, layerMeasure, List.map_map, Function.comp_def, PlacedEnsemble.toHaar]

lemma layerHaarMeasure_congr_emb {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    {l₁ l₂ : List (PlacedEnsemble S d k)}
    (h : l₁.map PlacedEnsemble.emb = l₂.map PlacedEnsemble.emb) :
    layerHaarMeasure l₁ = layerHaarMeasure l₂ := by
  simp only [layerHaarMeasure]
  congr 1
  have h1 : l₁.map PlacedEnsemble.toHaar =
      (l₁.map PlacedEnsemble.emb).map (fun e ↦ ⟨e, haarProbUnitary (Fin k → Fin d)⟩) := by
    simp [List.map_map, Function.comp_def, PlacedEnsemble.toHaar]
  have h2 : l₂.map PlacedEnsemble.toHaar =
      (l₂.map PlacedEnsemble.emb).map (fun e ↦ ⟨e, haarProbUnitary (Fin k → Fin d)⟩) := by
    simp [List.map_map, Function.comp_def, PlacedEnsemble.toHaar]
  rw [h1, h2, h]

lemma isProbabilityMeasure_layerMeasure {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    {layer : List (PlacedEnsemble S d k)} (hprob : IsProbLayer layer) :
    IsProbabilityMeasure (layerMeasure layer) := by
  refine isProbabilityMeasure_listMconv fun μ hμ ↦ ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hμ
  have : IsProbabilityMeasure g.dist := hprob g hg
  exact isProbabilityMeasure_embedMeasure g.emb g.dist

lemma isProbLayer_toHaar {S : Type*} {d k : ℕ} (layer : List (PlacedEnsemble S d k)) :
    IsProbLayer (layer.map PlacedEnsemble.toHaar) := by
  intro g hg
  obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
  exact haarProbUnitary_isProbabilityMeasure

lemma isProbabilityMeasure_layerHaarMeasure {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (layer : List (PlacedEnsemble S d k)) :
    IsProbabilityMeasure (layerHaarMeasure layer) :=
  isProbabilityMeasure_layerMeasure (isProbLayer_toHaar layer)

lemma pairwiseDisjointLayer_toHaar {S : Type*} {d k : ℕ}
    {layer : List (PlacedEnsemble S d k)} (hdisj : PairwiseDisjointLayer layer) :
    PairwiseDisjointLayer (layer.map PlacedEnsemble.toHaar) := by
  rw [PairwiseDisjointLayer, List.pairwise_map]
  exact hdisj

/-- Restrict every gate in a tail layer (disjoint from `e₁`) to the complementary site set
`compSites e₁`. -/
def restrictLayer {S : Type*} [DecidableEq S] {d k : ℕ} (e₁ : Fin k ↪ S) :
    (rest : List (PlacedEnsemble S d k)) →
      (∀ g ∈ rest, Disjoint (Set.range e₁) (Set.range g.emb)) →
      List (PlacedEnsemble (compSites e₁) d k)
  | [], _ => []
  | g :: rest, h =>
    ⟨restrictDisjointEmb e₁ g.emb (h g List.mem_cons_self), g.dist⟩ ::
      restrictLayer e₁ rest (fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg'))

lemma restrictLayer_nil {S : Type*} [DecidableEq S] {d k : ℕ} (e₁ : Fin k ↪ S)
    (h : ∀ g ∈ ([] : List (PlacedEnsemble S d k)), Disjoint (Set.range e₁) (Set.range g.emb)) :
    restrictLayer e₁ [] h = [] := by
  rfl

lemma restrictLayer_cons {S : Type*} [DecidableEq S] {d k : ℕ} (e₁ : Fin k ↪ S)
    (g : PlacedEnsemble S d k) (rest : List (PlacedEnsemble S d k))
    (h : ∀ x ∈ g :: rest, Disjoint (Set.range e₁) (Set.range x.emb)) :
    restrictLayer e₁ (g :: rest) h =
      ⟨restrictDisjointEmb e₁ g.emb (h g List.mem_cons_self), g.dist⟩ ::
        restrictLayer e₁ rest (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) := by rfl

lemma restrictLayer_length {S : Type*} [DecidableEq S] {d k : ℕ} (e₁ : Fin k ↪ S)
    (rest : List (PlacedEnsemble S d k))
    (hdisj : ∀ g ∈ rest, Disjoint (Set.range e₁) (Set.range g.emb)) :
    (restrictLayer e₁ rest hdisj).length = rest.length := by
  induction rest with
  | nil => rfl
  | cons g rest ih =>
    rw [restrictLayer_cons, List.length_cons, List.length_cons,
      ih (fun x hx ↦ hdisj x (List.mem_cons_of_mem _ hx))]

lemma restrictLayer_mem {S : Type*} [DecidableEq S] {d k : ℕ} (e₁ : Fin k ↪ S)
    (rest : List (PlacedEnsemble S d k))
    (hdisj : ∀ g ∈ rest, Disjoint (Set.range e₁) (Set.range g.emb))
    {g' : PlacedEnsemble (compSites e₁) d k}
    (hg' : g' ∈ restrictLayer e₁ rest hdisj) :
    ∃ g ∈ rest, (∀ i, (g'.emb i).1 = g.emb i) ∧ g'.dist = g.dist := by
  induction rest with
  | nil =>
    rw [restrictLayer_nil] at hg'
    cases hg'
  | cons g rest ih =>
    rw [restrictLayer_cons, List.mem_cons] at hg'
    rcases hg' with rfl | htail
    · exact ⟨g, List.mem_cons_self, fun _ ↦ rfl, rfl⟩
    · obtain ⟨g₀, hg₀, hemb, hdist⟩ :=
        ih (fun x hx ↦ hdisj x (List.mem_cons_of_mem _ hx)) htail
      exact ⟨g₀, List.mem_cons_of_mem _ hg₀, hemb, hdist⟩

lemma restrictLayer_isProb {S : Type*} [DecidableEq S] {d k : ℕ} (e₁ : Fin k ↪ S)
    (rest : List (PlacedEnsemble S d k))
    (hdisj : ∀ g ∈ rest, Disjoint (Set.range e₁) (Set.range g.emb))
    (hprob : IsProbLayer rest) :
    IsProbLayer (restrictLayer e₁ rest hdisj) := by
  intro g' hg'
  obtain ⟨g, hg, _, hdist⟩ := restrictLayer_mem e₁ rest hdisj hg'
  rw [hdist]
  exact hprob g hg

lemma restrictLayer_pairwiseDisjoint {S : Type*} [DecidableEq S] {d k : ℕ} (e₁ : Fin k ↪ S)
    (rest : List (PlacedEnsemble S d k))
    (hdisj : ∀ g ∈ rest, Disjoint (Set.range e₁) (Set.range g.emb))
    (hpw : PairwiseDisjointLayer rest) :
    PairwiseDisjointLayer (restrictLayer e₁ rest hdisj) := by
  induction rest with
  | nil =>
    rw [restrictLayer_nil]
    exact List.Pairwise.nil
  | cons g rest ih =>
    rw [PairwiseDisjointLayer, List.pairwise_cons] at hpw
    rw [restrictLayer_cons, PairwiseDisjointLayer, List.pairwise_cons]
    refine ⟨?_, ih (fun x hx ↦ hdisj x (List.mem_cons_of_mem _ hx)) hpw.2⟩
    intro g' hg'
    obtain ⟨g₀, hg₀, hemb, _⟩ := restrictLayer_mem e₁ rest
      (fun x hx ↦ hdisj x (List.mem_cons_of_mem _ hx)) hg'
    rw [Set.disjoint_left]
    rintro y ⟨a, ha⟩ ⟨b, hb⟩
    have hval : g.emb a = g₀.emb b := by
      have h1 : g.emb a = y.1 := congrArg Subtype.val ha
      have h2 : g₀.emb b = y.1 := (hemb b).symm.trans (congrArg Subtype.val hb)
      exact h1.trans h2.symm
    exact Set.disjoint_left.mp (hpw.1 g₀ hg₀) ⟨a, rfl⟩ ⟨b, hval.symm⟩

lemma restrictLayer_toHaar {S : Type*} [DecidableEq S] {d k : ℕ} (e₁ : Fin k ↪ S)
    (rest : List (PlacedEnsemble S d k))
    (hdisj : ∀ g ∈ rest, Disjoint (Set.range e₁) (Set.range g.emb)) :
    (restrictLayer e₁ rest hdisj).map PlacedEnsemble.toHaar =
      restrictLayer e₁ (rest.map PlacedEnsemble.toHaar)
        (fun g hg ↦ by
          obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
          exact hdisj g₀ hg₀) := by
  induction rest with
  | nil => rfl
  | cons g rest ih =>
    change _ :: (restrictLayer e₁ rest _).map PlacedEnsemble.toHaar =
      _ :: restrictLayer e₁ (rest.map PlacedEnsemble.toHaar) _
    congr 1
    exact ih (fun x hx ↦ hdisj x (List.mem_cons_of_mem _ hx))

/-- Moment operator of a tail layer disjoint from `e₁` factors as `1 ⊗ₖ M_{restrictLayer}`
under `splitMomentEquiv e₁ d t`. -/
lemma momentOp_layerMeasure_disjoint_reindex {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (e₁ : Fin k ↪ S) (rest : List (PlacedEnsemble S d k))
    (hdisj : ∀ g ∈ rest, Disjoint (Set.range e₁) (Set.range g.emb))
    (hprob : IsProbLayer rest) (t : ℕ) :
    Matrix.reindex (splitMomentEquiv e₁ d t) (splitMomentEquiv e₁ d t)
        (momentOp (layerMeasure rest) t) =
      (1 : Matrix ((Fin t → (Fin k → Fin d)) × (Fin t → (Fin k → Fin d)))
          ((Fin t → (Fin k → Fin d)) × (Fin t → (Fin k → Fin d))) ℂ) ⊗ₖ
        momentOp (layerMeasure (restrictLayer e₁ rest hdisj)) t := by
  induction rest with
  | nil =>
    rw [restrictLayer_nil]
    simp only [layerMeasure, List.map_nil, listMconv_nil, momentOp_dirac_one]
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
      Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    split_ifs <;> simp_all
  | cons g rest ih =>
    have hg_prob : IsProbabilityMeasure g.dist := hprob g List.mem_cons_self
    have hrest_prob : IsProbLayer rest := fun x hx ↦ hprob x (List.mem_cons_of_mem _ hx)
    have hrest_disj : ∀ x ∈ rest, Disjoint (Set.range e₁) (Set.range x.emb) :=
      fun x hx ↦ hdisj x (List.mem_cons_of_mem _ hx)
    have h1 : layerMeasure (g :: rest) = embedMeasure g.emb g.dist ∗ₘ layerMeasure rest := by
      simp only [layerMeasure, List.map_cons, listMconv_cons]
    have h2 : layerMeasure (restrictLayer e₁ (g :: rest) hdisj) =
        embedMeasure (restrictDisjointEmb e₁ g.emb (hdisj g List.mem_cons_self)) g.dist ∗ₘ
          layerMeasure (restrictLayer e₁ rest hrest_disj) := by
      rw [restrictLayer_cons]
      simp only [layerMeasure, List.map_cons, listMconv_cons]
    have : IsProbabilityMeasure (embedMeasure g.emb g.dist) :=
      isProbabilityMeasure_embedMeasure g.emb g.dist
    have : IsProbabilityMeasure (layerMeasure rest) :=
      isProbabilityMeasure_layerMeasure hrest_prob
    have : IsProbabilityMeasure (embedMeasure
        (restrictDisjointEmb e₁ g.emb (hdisj g List.mem_cons_self)) g.dist) :=
      isProbabilityMeasure_embedMeasure _ g.dist
    have : IsProbabilityMeasure (layerMeasure (restrictLayer e₁ rest hrest_disj)) :=
      isProbabilityMeasure_layerMeasure (restrictLayer_isProb e₁ rest hrest_disj hrest_prob)
    rw [h1, h2, momentOp_mconv, momentOp_mconv, reindex_mul_eq,
      momentOp_embedMeasure_disjoint_reindex e₁ g.emb (hdisj g List.mem_cons_self) g.dist t,
      ih hrest_disj hrest_prob, ← Matrix.mul_kronecker_mul, one_mul]

/-- Moment operator of a parallel layer `g :: rest` factors as `M_g ⊗ₖ M_{rest'}` under
`splitMomentEquiv g.emb d t`. -/
lemma momentOp_layerMeasure_cons_reindex {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (g : PlacedEnsemble S d k) (rest : List (PlacedEnsemble S d k))
    (hdisj : ∀ g' ∈ rest, Disjoint (Set.range g.emb) (Set.range g'.emb))
    (hg_prob : IsProbabilityMeasure g.dist) (hrest_prob : IsProbLayer rest) (t : ℕ) :
    Matrix.reindex (splitMomentEquiv g.emb d t) (splitMomentEquiv g.emb d t)
        (momentOp (layerMeasure (g :: rest)) t) =
      momentOp g.dist t ⊗ₖ momentOp (layerMeasure (restrictLayer g.emb rest hdisj)) t := by
  have h1 : layerMeasure (g :: rest) = embedMeasure g.emb g.dist ∗ₘ layerMeasure rest := by
    simp only [layerMeasure, List.map_cons, listMconv_cons]
  have : IsProbabilityMeasure (embedMeasure g.emb g.dist) :=
    isProbabilityMeasure_embedMeasure g.emb g.dist
  have : IsProbabilityMeasure (layerMeasure rest) :=
    isProbabilityMeasure_layerMeasure hrest_prob
  rw [h1, momentOp_mconv, reindex_mul_eq,
    momentOp_embedMeasure_reindex g.emb g.dist t,
    momentOp_layerMeasure_disjoint_reindex g.emb rest hdisj hrest_prob t,
    ← Matrix.mul_kronecker_mul, mul_one, one_mul]

/-- Factoring the Haar moment operator of `g :: rest` under `splitMomentEquiv g.emb d t`. -/
private lemma momentOp_layerHaar_cons_reindex {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (g : PlacedEnsemble S d k) (rest : List (PlacedEnsemble S d k))
    (hdisj : ∀ g' ∈ rest, Disjoint (Set.range g.emb) (Set.range g'.emb)) (t : ℕ) :
    Matrix.reindex (splitMomentEquiv g.emb d t) (splitMomentEquiv g.emb d t)
        (momentOp (layerHaarMeasure (g :: rest)) t) =
      haarMomentOp (Fin k → Fin d) t ⊗ₖ
        momentOp (layerHaarMeasure (restrictLayer g.emb rest hdisj)) t := by
  have hre := momentOp_layerMeasure_cons_reindex g.toHaar (rest.map PlacedEnsemble.toHaar)
    (fun g' hg' ↦ by
      obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg'
      exact hdisj g₀ hg₀)
    haarProbUnitary_isProbabilityMeasure (isProbLayer_toHaar rest) t
  rw [haarMomentOp_eq_momentOp, layerHaarMeasure, layerHaarMeasure, List.map_cons,
    restrictLayer_toHaar]
  exact hre

/-- The Haar moment operator of a pairwise-disjoint parallel layer is an orthogonal projection
(`IsStarProjection`). -/
theorem momentOp_layerHaarMeasure_isStarProjection {S : Type*} [Fintype S] [DecidableEq S]
    {d k : ℕ} (layer : List (PlacedEnsemble S d k)) (hpw : PairwiseDisjointLayer layer) (t : ℕ) :
    IsStarProjection (momentOp (layerHaarMeasure layer) t) := by
  induction hlen : layer.length generalizing S layer with
  | zero =>
    cases layer with
    | nil =>
      simp only [layerHaarMeasure, layerMeasure, List.map_nil, listMconv_nil, momentOp_dirac_one]
      exact ⟨mul_one 1, Matrix.conjTranspose_one⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    cases layer with
    | nil => simp at hlen
    | cons g rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [PairwiseDisjointLayer, List.pairwise_cons] at hpw
      have hre' := momentOp_layerHaar_cons_reindex g rest hpw.1 t
      have hrest_proj := ih (restrictLayer g.emb rest hpw.1)
        (restrictLayer_pairwiseDisjoint g.emb rest hpw.1 hpw.2)
        ((restrictLayer_length g.emb rest hpw.1).trans hlen)
      have hk_proj : IsStarProjection
          (haarMomentOp (Fin k → Fin d) t ⊗ₖ
            momentOp (layerHaarMeasure (restrictLayer g.emb rest hpw.1)) t) := by
        have h1 := haarMomentOp_isStarProjection (ι := Fin k → Fin d) t
        refine ⟨?_, ?_⟩
        · change _ * _ = _
          rw [← Matrix.mul_kronecker_mul, h1.isIdempotentElem.eq, hrest_proj.isIdempotentElem.eq]
        · change star _ = _
          rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
            ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
            h1.isSelfAdjoint.star_eq, hrest_proj.isSelfAdjoint.star_eq]
      have hback : momentOp (layerHaarMeasure (g :: rest)) t =
          Matrix.reindex (splitMomentEquiv g.emb d t).symm (splitMomentEquiv g.emb d t).symm
            (haarMomentOp (Fin k → Fin d) t ⊗ₖ
              momentOp (layerHaarMeasure (restrictLayer g.emb rest hpw.1)) t) := by
        rw [← hre']
        ext i j
        simp [Matrix.reindex_apply]
      rw [hback]
      refine ⟨?_, ?_⟩
      · change _ * _ = _
        rw [← reindex_mul_eq, hk_proj.isIdempotentElem.eq]
      · change star _ = _
        rw [Matrix.star_eq_conjTranspose, ← reindex_conjTranspose_eq,
          ← Matrix.star_eq_conjTranspose, hk_proj.isSelfAdjoint.star_eq]

private lemma pairwiseDisjointLayer_rec.{u} {d k : ℕ}
    (P : ∀ {S : Type u} [Fintype S] [DecidableEq S] (layer : List (PlacedEnsemble S d k)),
      PairwiseDisjointLayer layer → IsProbLayer layer → Prop)
    (hnil : ∀ {S : Type u} [Fintype S] [DecidableEq S],
      P ([] : List (PlacedEnsemble S d k)) ((pairwiseDisjointLayer_iff _).mpr List.Pairwise.nil)
        (fun _ h ↦ by cases h))
    (hcons : ∀ {S : Type u} [Fintype S] [DecidableEq S]
      (g : PlacedEnsemble S d k) (rest : List (PlacedEnsemble S d k))
      (hdisj : ∀ x ∈ rest, Disjoint (Set.range g.emb) (Set.range x.emb))
      (hpw_rest : PairwiseDisjointLayer rest)
      (hg_prob : IsProbabilityMeasure g.dist) (hrest_prob : IsProbLayer rest),
      P (restrictLayer g.emb rest hdisj)
        (restrictLayer_pairwiseDisjoint g.emb rest hdisj hpw_rest)
        (restrictLayer_isProb g.emb rest hdisj hrest_prob) →
      P (g :: rest) ((pairwiseDisjointLayer_iff _).mpr (List.pairwise_cons.mpr ⟨hdisj, hpw_rest⟩))
        (fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact hg_prob
          · exact hrest_prob x hmem)) :
    ∀ {S : Type u} [Fintype S] [DecidableEq S] (layer : List (PlacedEnsemble S d k))
      (hpw : PairwiseDisjointLayer layer) (hprob : IsProbLayer layer), P layer hpw hprob := by
  intro S _ _ layer hpw hprob
  induction hlen : layer.length generalizing S layer with
  | zero =>
    cases layer with
    | nil => exact hnil
    | cons _ _ => simp at hlen
  | succ n ih =>
    cases layer with
    | nil => simp at hlen
    | cons g rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hpw' := List.pairwise_cons.mp ((pairwiseDisjointLayer_iff _).mp hpw)
      have hg_prob : IsProbabilityMeasure g.dist := hprob g List.mem_cons_self
      have hrest_prob : IsProbLayer rest := fun x hx ↦ hprob x (List.mem_cons_of_mem _ hx)
      exact hcons g rest hpw'.1 hpw'.2 hg_prob hrest_prob
        (ih (restrictLayer g.emb rest hpw'.1)
          (restrictLayer_pairwiseDisjoint g.emb rest hpw'.1 hpw'.2)
          (restrictLayer_isProb g.emb rest hpw'.1 hrest_prob)
          ((restrictLayer_length g.emb rest hpw'.1).trans hlen))

private lemma reindex_splitMomentEquiv_one {S κ : Type*} [Fintype S] [DecidableEq S]
    [Fintype κ] (e : κ ↪ S) (d t : ℕ) :
    Matrix.reindex (splitMomentEquiv e d t) (splitMomentEquiv e d t)
      (1 : Matrix ((Fin t → S → Fin d) × (Fin t → S → Fin d))
        ((Fin t → S → Fin d) × (Fin t → S → Fin d)) ℂ) =
    (1 : Matrix ((Fin t → κ → Fin d) × (Fin t → κ → Fin d))
        ((Fin t → κ → Fin d) × (Fin t → κ → Fin d)) ℂ) ⊗ₖ
      (1 : Matrix ((Fin t → compSites e → Fin d) × (Fin t → compSites e → Fin d))
        ((Fin t → compSites e → Fin d) × (Fin t → compSites e → Fin d)) ℂ) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
    Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- `P_{\mathrm{layer}} M_{\mathrm{layer}} = P_{\mathrm{layer}}` for any pairwise-disjoint
parallel layer. -/
theorem momentOp_layerHaar_mul_layer {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (layer : List (PlacedEnsemble S d k)) (hpw : PairwiseDisjointLayer layer)
    (hprob : IsProbLayer layer) (t : ℕ) :
    momentOp (layerHaarMeasure layer) t * momentOp (layerMeasure layer) t =
      momentOp (layerHaarMeasure layer) t := by
  refine pairwiseDisjointLayer_rec
    (P := fun layer _ _ ↦
      momentOp (layerHaarMeasure layer) t * momentOp (layerMeasure layer) t =
        momentOp (layerHaarMeasure layer) t)
    (by simp [layerHaarMeasure, layerMeasure, listMconv_nil, momentOp_dirac_one])
    (fun g rest hdisj _ hg_prob hrest_prob ih ↦ ?_) layer hpw hprob
  have hM := momentOp_layerMeasure_cons_reindex g rest hdisj hg_prob hrest_prob t
  have hP' := momentOp_layerHaar_cons_reindex g rest hdisj t
  apply (Matrix.reindex (splitMomentEquiv g.emb d t) (splitMomentEquiv g.emb d t)).injective
  rw [reindex_mul_eq, hP', hM, ← Matrix.mul_kronecker_mul, haarMomentOp_mul_momentOp g.dist t, ih]

/-- `M_{\mathrm{layer}} P_{\mathrm{layer}} = P_{\mathrm{layer}}` for any pairwise-disjoint
parallel layer. -/
theorem momentOp_layer_mul_layerHaar {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (layer : List (PlacedEnsemble S d k)) (hpw : PairwiseDisjointLayer layer)
    (hprob : IsProbLayer layer) (t : ℕ) :
    momentOp (layerMeasure layer) t * momentOp (layerHaarMeasure layer) t =
      momentOp (layerHaarMeasure layer) t := by
  refine pairwiseDisjointLayer_rec
    (P := fun layer _ _ ↦
      momentOp (layerMeasure layer) t * momentOp (layerHaarMeasure layer) t =
        momentOp (layerHaarMeasure layer) t)
    (by simp [layerHaarMeasure, layerMeasure, listMconv_nil, momentOp_dirac_one])
    (fun g rest hdisj _ hg_prob hrest_prob ih ↦ ?_) layer hpw hprob
  have hM := momentOp_layerMeasure_cons_reindex g rest hdisj hg_prob hrest_prob t
  have hP' := momentOp_layerHaar_cons_reindex g rest hdisj t
  apply (Matrix.reindex (splitMomentEquiv g.emb d t) (splitMomentEquiv g.emb d t)).injective
  rw [reindex_mul_eq, hM, hP', ← Matrix.mul_kronecker_mul, momentOp_mul_haarMomentOp g.dist t, ih]

private lemma reindex_layerHaar_add_sub {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (gate : PlacedEnsemble S d k) (rest : List (PlacedEnsemble S d k))
    (hdisj : ∀ x ∈ rest, Disjoint (Set.range gate.emb) (Set.range x.emb))
    (t : ℕ) (g_val : ℝ) :
    Matrix.reindex (splitMomentEquiv gate.emb d t) (splitMomentEquiv gate.emb d t)
      (momentOp (layerHaarMeasure (gate :: rest)) t +
        ((g_val ^ 2 : ℝ) : ℂ) • (1 - momentOp (layerHaarMeasure (gate :: rest)) t)) =
    haarMomentOp (Fin k → Fin d) t ⊗ₖ
        momentOp (layerHaarMeasure (restrictLayer gate.emb rest hdisj)) t +
      ((g_val ^ 2 : ℝ) : ℂ) • ((1 : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix _ _ ℂ) -
        haarMomentOp (Fin k → Fin d) t ⊗ₖ
        momentOp (layerHaarMeasure (restrictLayer gate.emb rest hdisj)) t) := by
  rw [← momentOp_layerHaar_cons_reindex gate rest hdisj t,
    ← reindex_splitMomentEquiv_one gate.emb d t]
  ext p q
  simp [Matrix.reindex_apply]

/-- **Parallel-layer Loewner upper bound** (Appendix B Eq. `eq:R_odd_ineq_prf`, `main.tex`
lines 423–429): if every gate `g` in a pairwise-disjoint parallel layer satisfies
`1 - \Delta_g^{(t)} \le g_{\mathrm{val}}` with `0 \le g_{\mathrm{val}} \le 1`, then
`M_{\mathrm{layer}} M_{\mathrm{layer}}^\dagger \le P_{\mathrm{layer}} +`
`g_{\mathrm{val}}^2 (1 - P_{\mathrm{layer}})`. -/
theorem momentOp_layerMeasure_mul_conjTranspose_le {S : Type*} [Fintype S] [DecidableEq S]
    {d k : ℕ} (layer : List (PlacedEnsemble S d k)) (hpw : PairwiseDisjointLayer layer)
    (hprob : IsProbLayer layer) (t : ℕ) {g_val : ℝ} (hg0 : 0 ≤ g_val) (hg1 : g_val ≤ 1)
    (hgap : ∀ gate ∈ layer, 1 - spectralGap gate.dist t ≤ g_val) :
    open scoped MatrixOrder in
    momentOp (layerMeasure layer) t * (momentOp (layerMeasure layer) t)ᴴ ≤
      momentOp (layerHaarMeasure layer) t +
        ((g_val ^ 2 : ℝ) : ℂ) • (1 - momentOp (layerHaarMeasure layer) t) := by
  open scoped MatrixOrder in
  refine pairwiseDisjointLayer_rec
    (P := fun layer _ _ ↦
      (∀ gate ∈ layer, 1 - spectralGap gate.dist t ≤ g_val) →
      momentOp (layerMeasure layer) t * (momentOp (layerMeasure layer) t)ᴴ ≤
        momentOp (layerHaarMeasure layer) t +
          ((g_val ^ 2 : ℝ) : ℂ) • (1 - momentOp (layerHaarMeasure layer) t))
    (fun _ ↦ by simp [layerMeasure, layerHaarMeasure, listMconv_nil, momentOp_dirac_one])
    (fun gate rest hdisj hpw_rest hg_prob hrest_prob ih hgap' ↦ ?_) layer hpw hprob hgap
  refine le_of_reindex_le (splitMomentEquiv gate.emb d t) ?_
  rw [reindex_mul_eq, reindex_conjTranspose_eq,
    momentOp_layerMeasure_cons_reindex gate rest hdisj hg_prob hrest_prob t,
    reindex_layerHaar_add_sub gate rest hdisj t g_val]
  have hgate_le := momentOp_mul_conjTranspose_le_haar_add gate.dist t hg0
    (hgap' gate List.mem_cons_self)
  have hrest_le := ih fun g' hg' ↦ by
    obtain ⟨g₀, hg₀, _, heq⟩ := restrictLayer_mem gate.emb rest hdisj hg'
    rw [heq]
    exact hgap' g₀ (List.mem_cons_of_mem _ hg₀)
  exact kronecker_mul_conjTranspose_le hg0 hg1
    (haarMomentOp_isStarProjection (ι := Fin k → Fin d) t)
    (momentOp_layerHaarMeasure_isStarProjection (restrictLayer gate.emb rest hdisj)
      (restrictLayer_pairwiseDisjoint gate.emb rest hdisj hpw_rest) t)
    hgate_le hrest_le

/-- Adjoint counterpart of `momentOp_layerMeasure_mul_conjTranspose_le`:
`M_{\mathrm{layer}}^\dagger M_{\mathrm{layer}} \le P_{\mathrm{layer}} +`
`g_{\mathrm{val}}^2 (1 - P_{\mathrm{layer}})`. -/
theorem conjTranspose_mul_momentOp_layerMeasure_le {S : Type*} [Fintype S] [DecidableEq S]
    {d k : ℕ} (layer : List (PlacedEnsemble S d k)) (hpw : PairwiseDisjointLayer layer)
    (hprob : IsProbLayer layer) (t : ℕ) {g_val : ℝ} (hg0 : 0 ≤ g_val) (hg1 : g_val ≤ 1)
    (hgap : ∀ gate ∈ layer, 1 - spectralGap gate.dist t ≤ g_val) :
    open scoped MatrixOrder in
    (momentOp (layerMeasure layer) t)ᴴ * momentOp (layerMeasure layer) t ≤
      momentOp (layerHaarMeasure layer) t +
        ((g_val ^ 2 : ℝ) : ℂ) • (1 - momentOp (layerHaarMeasure layer) t) := by
  open scoped MatrixOrder in
  refine pairwiseDisjointLayer_rec
    (P := fun layer _ _ ↦
      (∀ gate ∈ layer, 1 - spectralGap gate.dist t ≤ g_val) →
      (momentOp (layerMeasure layer) t)ᴴ * momentOp (layerMeasure layer) t ≤
        momentOp (layerHaarMeasure layer) t +
          ((g_val ^ 2 : ℝ) : ℂ) • (1 - momentOp (layerHaarMeasure layer) t))
    (fun _ ↦ by simp [layerMeasure, layerHaarMeasure, listMconv_nil, momentOp_dirac_one])
    (fun gate rest hdisj hpw_rest hg_prob hrest_prob ih hgap' ↦ ?_) layer hpw hprob hgap
  refine le_of_reindex_le (splitMomentEquiv gate.emb d t) ?_
  rw [reindex_mul_eq, reindex_conjTranspose_eq,
    momentOp_layerMeasure_cons_reindex gate rest hdisj hg_prob hrest_prob t,
    reindex_layerHaar_add_sub gate rest hdisj t g_val]
  have hgate_le := conjTranspose_mul_momentOp_le_haar_add gate.dist t hg0
    (hgap' gate List.mem_cons_self)
  have hrest_le := ih fun g' hg' ↦ by
    obtain ⟨g₀, hg₀, _, heq⟩ := restrictLayer_mem gate.emb rest hdisj hg'
    rw [heq]
    exact hgap' g₀ (List.mem_cons_of_mem _ hg₀)
  have h := kronecker_mul_conjTranspose_le hg0 hg1
    (haarMomentOp_isStarProjection (ι := Fin k → Fin d) t)
    (momentOp_layerHaarMeasure_isStarProjection (restrictLayer gate.emb rest hdisj)
      (restrictLayer_pairwiseDisjoint gate.emb rest hdisj hpw_rest) t)
    (by rwa [Matrix.conjTranspose_conjTranspose])
    (by rwa [Matrix.conjTranspose_conjTranspose])
  simpa [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose] using h

/-- Parallel-layer residual Loewner bound (Appendix B Eqs. `eq:R_odd_layer_ineq` and
`eq:R_even_layer_ineq`, `main.tex` L418–421):
`(M_{\mathrm{layer}} - P_{\mathrm{layer}})(M_{\mathrm{layer}} - P_{\mathrm{layer}})^\dagger`
`\le g_{\mathrm{val}}^2 (1 - P_{\mathrm{layer}})`. -/
theorem layerResidual_mul_conjTranspose_le {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (layer : List (PlacedEnsemble S d k)) (hpw : PairwiseDisjointLayer layer)
    (hprob : IsProbLayer layer) (t : ℕ) {g_val : ℝ} (hg0 : 0 ≤ g_val) (hg1 : g_val ≤ 1)
    (hgap : ∀ gate ∈ layer, 1 - spectralGap gate.dist t ≤ g_val) :
    open scoped MatrixOrder in
    (momentOp (layerMeasure layer) t - momentOp (layerHaarMeasure layer) t) *
        (momentOp (layerMeasure layer) t - momentOp (layerHaarMeasure layer) t)ᴴ ≤
      ((g_val ^ 2 : ℝ) : ℂ) • (1 - momentOp (layerHaarMeasure layer) t) := by
  open scoped MatrixOrder in
  set M := momentOp (layerMeasure layer) t
  set P := momentOp (layerHaarMeasure layer) t
  have hP := momentOp_layerHaarMeasure_isStarProjection layer hpw t
  have hPsa : Pᴴ = P := hP.isSelfAdjoint.star_eq
  have hPsq : P * P = P := hP.isIdempotentElem.eq
  have hPM : P * M = P := momentOp_layerHaar_mul_layer layer hpw hprob t
  have hMP : M * P = P := momentOp_layer_mul_layerHaar layer hpw hprob t
  have hPMh : P * Mᴴ = P := by
    have := congrArg Matrix.conjTranspose hMP
    simpa [Matrix.conjTranspose_mul, hPsa] using this
  have hRR : (M - P) * (M - P)ᴴ = M * Mᴴ - P := by
    rw [Matrix.conjTranspose_sub, hPsa, sub_mul, mul_sub, mul_sub, hMP, hPMh, hPsq]
    abel
  rw [hRR]
  have hle := momentOp_layerMeasure_mul_conjTranspose_le layer hpw hprob t hg0 hg1 hgap
  exact sub_le_iff_le_add'.mpr hle

/-- Adjoint parallel-layer residual Loewner bound (used in Appendix B Eq. `eq:prop_bw_prf3`,
`main.tex` L464):
`(M_{\mathrm{layer}} - P_{\mathrm{layer}})^\dagger (M_{\mathrm{layer}} - P_{\mathrm{layer}})`
`\le g_{\mathrm{val}}^2 (1 - P_{\mathrm{layer}})`. -/
theorem layerResidual_conjTranspose_mul_le {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (layer : List (PlacedEnsemble S d k)) (hpw : PairwiseDisjointLayer layer)
    (hprob : IsProbLayer layer) (t : ℕ) {g_val : ℝ} (hg0 : 0 ≤ g_val) (hg1 : g_val ≤ 1)
    (hgap : ∀ gate ∈ layer, 1 - spectralGap gate.dist t ≤ g_val) :
    open scoped MatrixOrder in
    (momentOp (layerMeasure layer) t - momentOp (layerHaarMeasure layer) t)ᴴ *
        (momentOp (layerMeasure layer) t - momentOp (layerHaarMeasure layer) t) ≤
      ((g_val ^ 2 : ℝ) : ℂ) • (1 - momentOp (layerHaarMeasure layer) t) := by
  open scoped MatrixOrder in
  set M := momentOp (layerMeasure layer) t
  set P := momentOp (layerHaarMeasure layer) t
  have hP := momentOp_layerHaarMeasure_isStarProjection layer hpw t
  have hPsa : Pᴴ = P := hP.isSelfAdjoint.star_eq
  have hPsq : P * P = P := hP.isIdempotentElem.eq
  have hPM : P * M = P := momentOp_layerHaar_mul_layer layer hpw hprob t
  have hMP : M * P = P := momentOp_layer_mul_layerHaar layer hpw hprob t
  have hMhP : Mᴴ * P = P := by
    have := congrArg Matrix.conjTranspose hPM
    simpa [Matrix.conjTranspose_mul, hPsa] using this
  have hRR : (M - P)ᴴ * (M - P) = Mᴴ * M - P := by
    rw [Matrix.conjTranspose_sub, hPsa, sub_mul, mul_sub, mul_sub, hPM, hMhP, hPsq]
    abel
  rw [hRR]
  have hle := conjTranspose_mul_momentOp_layerMeasure_le layer hpw hprob t hg0 hg1 hgap
  exact sub_le_iff_le_add'.mpr hle

end ParallelLayers

end Papers.arxiv_2504_07390

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Haoxuan Chen, Yuehaw Khoo, Lexing
   Ying, "Sketch Tomography: Hybridizing Classical Shadow and Matrix Product State",
   arXiv:2512.03333 (v2), https://arxiv.org/abs/2512.03333. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03333.PauliBasis

/-!
# Subsystem Embeddings, Single-Site Pauli Lifts, and Prefix/Suffix Splitting

This module formalizes subsystem embeddings (`embedOn`), single-site Pauli lifts (`pauliLift`),
prefix/suffix qubit index partitions (`prefixSites`, `suffixSites`), operator norm bounds, and
subsystem Pauli completeness used by the classical-shadow and sketch-tomography modules of
`arXiv:2512.03333v2`.

## Main declarations

* `pauliLift`, `isHermitian_pauliLift`, `commute_pauliLift_of_ne`,
  `opNorm_toEuclideanCLM_pauliLift`.
* `embedOn`, `embedOn_mul`, `commute_embedOn_of_disjoint`, `opNorm_toEuclideanCLM_embedOn_le`.
* `prefixSites`, `suffixSites`, `disjoint_prefixSites_suffixSites`, `embedOn_piKronecker`,
  `embedOn_prefix_mul_pauliLift_mul_embedOn_suffix`, `embedOn_prefix_mul_embedOn_suffix`,
  `eq_sum_trace_mul_piKronecker_scaledPauli`.

## Source correspondence

* `sn-article.tex`: §2, §3.2, §4.1–§4.2 (`L_k`, `R_k`, `σ_k^{i_k}`, and subsystem Pauli
  expansions).

## Formalization Notes

None.
-/

public section

open Matrix Complex
open scoped ComplexOrder Kronecker Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2512_03333

/-! ### 1. Single-site Pauli lifts (`pauliLift`) -/

section PauliLift

/-- Single-site Pauli operator `σ_l^{i}` lifted to `n` qubits via `Matrix.subsystemLift`. -/
noncomputable def pauliLift {n : ℕ} (l : Fin n) (i : Fin 4) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.subsystemLift l (scaledPauli i)

/-- Definitional expansion of `pauliLift`. -/
theorem pauliLift_def {n : ℕ} (l : Fin n) (i : Fin 4) :
    pauliLift l i = Matrix.subsystemLift l (scaledPauli i) := by rfl

@[simp, grind =]
theorem pauliLift_apply {n : ℕ} (l : Fin n) (i : Fin 4) (x y : Fin n → Fin 2) :
    pauliLift l i x y = if ∀ j, j ≠ l → x j = y j then scaledPauli i (x l) (y l) else 0 := by
  rw [pauliLift_def, Matrix.subsystemLift_apply]
  congr

/-- Every single-site Pauli lift `pauliLift l i` is Hermitian. -/
theorem isHermitian_pauliLift {n : ℕ} (l : Fin n) (i : Fin 4) : (pauliLift l i).IsHermitian := by
  rw [pauliLift_def, Matrix.IsHermitian, ← Matrix.subsystemLift_conjTranspose,
    (isHermitian_scaledPauli i).eq]

/-- Distinct-site `pauliLift` operators commute. -/
theorem commute_pauliLift_of_ne {n : ℕ} {l₁ l₂ : Fin n} (h : l₁ ≠ l₂) (i₁ i₂ : Fin 4) :
    pauliLift l₁ i₁ * pauliLift l₂ i₂ = pauliLift l₂ i₂ * pauliLift l₁ i₁ :=
  Matrix.commute_subsystemLift_of_ne h _ _

end PauliLift

/-! ### 2. Subset operator embeddings (`embedOn`) -/

section EmbedOn

private def splitSubsetEquiv {n : ℕ} (S : Finset (Fin n)) :
    (Fin n → Fin 2) ≃ (S → Fin 2) × ({l : Fin n // l ∉ S} → Fin 2) where
  toFun x := (fun l ↦ x l.1, fun l ↦ x l.1)
  invFun p l := if h : l ∈ S then p.1 ⟨l, h⟩ else p.2 ⟨l, h⟩
  left_inv x := by ext l; by_cases h : l ∈ S <;> simp [h]
  right_inv p := by
    ext l
    · simp [l.2]
    · simp [l.2]

/-- Embedding a subsystem matrix on sites `S ⊆ Fin n` into the full `n`-qubit space as `A_S ⊗ I`. -/
def embedOn {n : ℕ} (S : Finset (Fin n)) (A : Matrix (S → Fin 2) (S → Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y ↦ if ∀ l ∉ S, x l = y l then A (fun l ↦ x l.1) (fun l ↦ y l.1) else 0

/-- Definitional expansion of `embedOn`. -/
theorem embedOn_def {n : ℕ} (S : Finset (Fin n)) (A : Matrix (S → Fin 2) (S → Fin 2) ℂ) :
    embedOn S A =
      Matrix.of fun x y ↦ if ∀ l ∉ S, x l = y l then A (fun l ↦ x l.1) (fun l ↦ y l.1) else 0 := by
  rfl

@[simp, grind =]
theorem embedOn_apply {n : ℕ} (S : Finset (Fin n))
    (A : Matrix (S → Fin 2) (S → Fin 2) ℂ) (x y : Fin n → Fin 2) :
    embedOn S A x y = if ∀ l ∉ S, x l = y l then A (fun l ↦ x l.1) (fun l ↦ y l.1) else 0 := by
  rfl

private theorem embedOn_eq_submatrix_kronecker {n : ℕ} (S : Finset (Fin n))
    (A : Matrix (S → Fin 2) (S → Fin 2) ℂ) :
    embedOn S A =
      (A ⊗ₖ (1 : Matrix ({l : Fin n // l ∉ S} → Fin 2) ({l : Fin n // l ∉ S} → Fin 2) ℂ)).submatrix
        (splitSubsetEquiv S) (splitSubsetEquiv S) := by
  ext x y
  simp only [embedOn_apply, submatrix_apply]
  have hiff : (fun l : {l : Fin n // l ∉ S} ↦ x l.1) = (fun l : {l : Fin n // l ∉ S} ↦ y l.1) ↔
      ∀ l ∉ S, x l = y l := by
    simp [funext_iff]
  change (if ∀ l ∉ S, x l = y l then A (fun l ↦ x l.1) (fun l ↦ y l.1) else 0) =
    A (splitSubsetEquiv S x).1 (splitSubsetEquiv S y).1 *
      (1 : Matrix ({l : Fin n // l ∉ S} → Fin 2) ({l : Fin n // l ∉ S} → Fin 2) ℂ)
        (splitSubsetEquiv S x).2 (splitSubsetEquiv S y).2
  simp only [Matrix.one_apply, splitSubsetEquiv]
  by_cases h : ∀ l ∉ S, x l = y l
  · simp [eq_true h, hiff.mpr h]
  · simp [eq_false h, mt hiff.mp h]

@[simp]
theorem embedOn_zero {n : ℕ} (S : Finset (Fin n)) :
    embedOn S (0 : Matrix (S → Fin 2) (S → Fin 2) ℂ) = 0 := by
  ext x y; simp

@[simp]
theorem embedOn_one {n : ℕ} (S : Finset (Fin n)) :
    embedOn S (1 : Matrix (S → Fin 2) (S → Fin 2) ℂ) = 1 := by
  rw [embedOn_eq_submatrix_kronecker, Matrix.one_kronecker_one]
  ext x y
  simp only [submatrix_apply, Matrix.one_apply, (splitSubsetEquiv S).injective.eq_iff]

@[simp]
theorem embedOn_add {n : ℕ} (S : Finset (Fin n))
    (A B : Matrix (S → Fin 2) (S → Fin 2) ℂ) :
    embedOn S (A + B) = embedOn S A + embedOn S B := by
  ext x y
  by_cases h : ∀ l ∉ S, x l = y l
  · simp [eq_true h]
  · simp [eq_false h]

@[simp]
theorem embedOn_smul {n : ℕ} (S : Finset (Fin n)) (c : ℂ)
    (A : Matrix (S → Fin 2) (S → Fin 2) ℂ) :
    embedOn S (c • A) = c • embedOn S A := by
  ext x y
  by_cases h : ∀ l ∉ S, x l = y l
  · simp [eq_true h]
  · simp [eq_false h]

@[simp]
theorem embedOn_conjTranspose {n : ℕ} (S : Finset (Fin n))
    (A : Matrix (S → Fin 2) (S → Fin 2) ℂ) :
    embedOn S Aᴴ = (embedOn S A)ᴴ := by
  ext x y
  simp only [embedOn_apply, conjTranspose_apply, apply_ite star, star_zero]
  congr 1; simp [eq_comm]

theorem isHermitian_embedOn_iff {n : ℕ} (S : Finset (Fin n))
    (A : Matrix (S → Fin 2) (S → Fin 2) ℂ) :
    (embedOn S A).IsHermitian ↔ A.IsHermitian := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [IsHermitian, ← embedOn_conjTranspose, h.eq]⟩
  ext u v
  let x : Fin n → Fin 2 := fun l ↦ if hl : l ∈ S then u ⟨l, hl⟩ else 0
  let y : Fin n → Fin 2 := fun l ↦ if hl : l ∈ S then v ⟨l, hl⟩ else 0
  have hx : ∀ l ∉ S, x l = y l := fun l hl ↦ by simp [x, y, hl]
  have hx' : ∀ l ∉ S, y l = x l := fun l hl ↦ (hx l hl).symm
  have hc := congrFun₂ h x y
  simp only [conjTranspose_apply, embedOn_apply, eq_true hx, eq_true hx', ↓reduceIte] at hc
  simpa [x, y] using hc

theorem embedOn_mul {n : ℕ} (S : Finset (Fin n))
    (A B : Matrix (S → Fin 2) (S → Fin 2) ℂ) :
    embedOn S (A * B) = embedOn S A * embedOn S B := by
  rw [embedOn_eq_submatrix_kronecker, embedOn_eq_submatrix_kronecker,
    embedOn_eq_submatrix_kronecker, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one]

/-- Disjoint-site embedded operators commute. -/
theorem commute_embedOn_of_disjoint {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hdisj : Disjoint S₁ S₂)
    (A : Matrix (S₁ → Fin 2) (S₁ → Fin 2) ℂ)
    (B : Matrix (S₂ → Fin 2) (S₂ → Fin 2) ℂ) :
    embedOn S₁ A * embedOn S₂ B = embedOn S₂ B * embedOn S₁ A := by
  classical
  ext x y
  simp only [Matrix.mul_apply, embedOn_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  have h12 : ∀ l ∈ S₁, l ∉ S₂ := fun l hl ↦ Finset.disjoint_left.mp hdisj hl
  have h21 : ∀ l ∈ S₂, l ∉ S₁ := fun l hl ↦ Finset.disjoint_right.mp hdisj hl
  by_cases hout : ∀ l, l ∉ S₁ → l ∉ S₂ → x l = y l
  · let z₁ : Fin n → Fin 2 := fun l ↦ if l ∈ S₁ then y l else x l
    let z₂ : Fin n → Fin 2 := fun l ↦ if l ∈ S₂ then y l else x l
    have hz₁_l : ∀ l ∉ S₁, x l = z₁ l := fun l hl ↦ by simp [z₁, hl]
    have hz₁_r : ∀ l ∉ S₂, z₁ l = y l := fun l hl ↦ by
      by_cases hl1 : l ∈ S₁
      · simp [z₁, hl1]
      · simp [z₁, hl1, hout l hl1 hl]
    have hz₂_l : ∀ l ∉ S₂, x l = z₂ l := fun l hl ↦ by simp [z₂, hl]
    have hz₂_r : ∀ l ∉ S₁, z₂ l = y l := fun l hl ↦ by
      by_cases hl2 : l ∈ S₂
      · simp [z₂, hl2]
      · simp [z₂, hl2, hout l hl hl2]
    rw [Finset.sum_eq_single z₁, Finset.sum_eq_single z₂]
    · have hfx1 : (fun l : S₁ ↦ z₁ l.1) = (fun l : S₁ ↦ y l.1) := funext fun l ↦ by simp [z₁, l.2]
      have hfx2 : (fun l : S₂ ↦ z₁ l.1) = (fun l : S₂ ↦ x l.1) :=
        funext fun l ↦ by simp [z₁, h21 l.1 l.2]
      have hgx1 : (fun l : S₂ ↦ z₂ l.1) = (fun l : S₂ ↦ y l.1) := funext fun l ↦ by simp [z₂, l.2]
      have hgx2 : (fun l : S₁ ↦ z₂ l.1) = (fun l : S₁ ↦ x l.1) :=
        funext fun l ↦ by simp [z₂, h12 l.1 l.2]
      simp [eq_true hz₁_l, eq_true hz₁_r, eq_true hz₂_l, eq_true hz₂_r,
        hfx1, hfx2, hgx1, hgx2, mul_comm]
    · intro z _ hz
      split_ifs with hxz hzy
      · exfalso; apply hz; ext l
        by_cases hl2 : l ∈ S₂
        · simp [z₂, hl2, (hxz l (h21 l hl2)).symm]
        · simp [z₂, hl2, (hzy l hl2).symm]
      · rfl
      · rfl
    · intro h; exact False.elim (h (Finset.mem_univ z₂))
    · intro z _ hz
      split_ifs with hxz hzy
      · exfalso; apply hz; ext l
        by_cases hl1 : l ∈ S₁
        · simp [z₁, hl1, (hxz l (h12 l hl1)).symm]
        · simp [z₁, hl1, (hzy l hl1).symm]
      · rfl
      · rfl
    · intro h; exact False.elim (h (Finset.mem_univ z₁))
  · push Not at hout
    obtain ⟨l, hl1, hl2, hxy⟩ := hout
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro z _; split_ifs with hxz hzy
      · exact False.elim (hxy ((hzy l hl2).trans (hxz l hl1)))
      · rfl
      · rfl
    · intro z _; split_ifs with hxz hzy
      · exact False.elim (hxy ((hzy l hl1).trans (hxz l hl2)))
      · rfl
      · rfl

/-- The operator 2-norm of `embedOn S A` is at most the operator 2-norm of `A`. -/
theorem opNorm_toEuclideanCLM_embedOn_le {n : ℕ} (S : Finset (Fin n))
    (A : Matrix (S → Fin 2) (S → Fin 2) ℂ) :
    ‖Matrix.toEuclideanCLM (n := Fin n → Fin 2) (𝕜 := ℂ) (embedOn S A)‖ ≤
      ‖Matrix.toEuclideanCLM (n := S → Fin 2) (𝕜 := ℂ) A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let e := splitSubsetEquiv S
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin n → Fin 2) (𝕜 := ℂ) (embedOn S A) x‖ ^ 2 ≤
      (‖Matrix.toEuclideanCLM (n := S → Fin 2) (𝕜 := ℂ) A‖ * ‖x‖) ^ 2 := by
    let slice : ({l : Fin n // l ∉ S} → Fin 2) → EuclideanSpace ℂ (S → Fin 2) :=
      fun τ ↦ WithLp.toLp 2 fun u ↦ x.ofLp (e.symm (u, τ))
    have hnormx : ‖x‖ ^ 2 = ∑ τ, ‖slice τ‖ ^ 2 := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_equiv (e.trans (Equiv.prodComm _ _))
        (fun σ ↦ ‖x.ofLp σ‖ ^ 2)
        (fun p : ({l : Fin n // l ∉ S} → Fin 2) × (S → Fin 2) ↦ ‖x.ofLp (e.symm (p.2, p.1))‖ ^ 2)
        (fun σ ↦ by simp [e])]
      rw [Fintype.sum_prod_type]
    have hnormy : ‖Matrix.toEuclideanCLM (n := Fin n → Fin 2) (𝕜 := ℂ) (embedOn S A) x‖ ^ 2 =
        ∑ τ, ‖Matrix.toEuclideanCLM (n := S → Fin 2) (𝕜 := ℂ) A (slice τ)‖ ^ 2 := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_equiv (e.trans (Equiv.prodComm _ _))
        (fun σ ↦ ‖(Matrix.toEuclideanCLM (n := Fin n → Fin 2) (𝕜 := ℂ)
          (embedOn S A) x).ofLp σ‖ ^ 2)
        (fun p : ({l : Fin n // l ∉ S} → Fin 2) × (S → Fin 2) ↦
          ‖(Matrix.toEuclideanCLM (n := Fin n → Fin 2) (𝕜 := ℂ) (embedOn S A) x).ofLp
            (e.symm (p.2, p.1))‖ ^ 2)
        (fun σ ↦ by simp [e])]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      have hentry :
          (Matrix.toEuclideanCLM (n := Fin n → Fin 2) (𝕜 := ℂ) (embedOn S A) x).ofLp
              (e.symm (u, τ)) =
            (Matrix.toEuclideanCLM (n := S → Fin 2) (𝕜 := ℂ) A (slice τ)).ofLp u := by
        simp only [Matrix.toEuclideanCLM_apply_apply]
        change ∑ y, embedOn S A (e.symm (u, τ)) y * x.ofLp y =
          ∑ v : S → Fin 2, A u v * (slice τ).ofLp v
        rw [Fintype.sum_equiv e
          (fun y ↦ embedOn S A (e.symm (u, τ)) y * x.ofLp y)
          (fun p ↦ embedOn S A (e.symm (u, τ)) (e.symm p) * x.ofLp (e.symm p))
          (fun y ↦ by simp [e])]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_eq_single τ]
        · have h1 : ∀ l ∉ S, e.symm (u, τ) l = e.symm (v, τ) l := fun l hl ↦ by
            simp [e, splitSubsetEquiv, hl]
          have h2 : (fun l : S ↦ e.symm (u, τ) l.1) = u := by
            ext l; simp [e, splitSubsetEquiv, l.2]
          have h3 : (fun l : S ↦ e.symm (v, τ) l.1) = v := by
            ext l; simp [e, splitSubsetEquiv, l.2]
          simp [embedOn_apply, eq_true h1, h2, h3, slice]
        · intro τ' _ hτ
          have hnot : ¬ ∀ l ∉ S, e.symm (u, τ) l = e.symm (v, τ') l := fun hall ↦
            hτ <| funext fun l ↦ by
              have := hall l.1 l.2
              simpa [e, splitSubsetEquiv, l.2] using this.symm
          simp [embedOn_apply, eq_false hnot]
        · intro h; exact False.elim (h (Finset.mem_univ τ))
      rw [hentry]
    rw [hnormy, mul_pow, hnormx, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    have hbd := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (n := S → Fin 2) (𝕜 := ℂ) A) (slice τ)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin n → Fin 2) (𝕜 := ℂ) (embedOn S A) x),
    norm_nonneg (Matrix.toEuclideanCLM (n := S → Fin 2) (𝕜 := ℂ) A), norm_nonneg x,
    mul_nonneg (norm_nonneg (Matrix.toEuclideanCLM (n := S → Fin 2) (𝕜 := ℂ) A)) (norm_nonneg x)]

/-- The operator 2-norm of `pauliLift l i` equals `1 / √2`. -/
@[simp]
theorem opNorm_toEuclideanCLM_pauliLift {n : ℕ} (l : Fin n) (i : Fin 4) :
    ‖Matrix.toEuclideanCLM (n := Fin n → Fin 2) (𝕜 := ℂ) (pauliLift l i)‖ = 1 / Real.sqrt 2 := by
  let S : Finset (Fin n) := {l}
  have heq : pauliLift l i = embedOn S (Matrix.piKronecker fun _ : S ↦ scaledPauli i) := by
    ext x y
    simp only [pauliLift_apply, embedOn_apply, Matrix.piKronecker_apply]
    have huniv : ∏ a : S, scaledPauli i (x a.1) (y a.1) = scaledPauli i (x l) (y l) := by
      rw [Finset.prod_eq_single ⟨l, Finset.mem_singleton_self l⟩]
      · intro b _ hb; exact False.elim (hb (Subsingleton.elim b _))
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [huniv]
    have hiff : (∀ j, j ≠ l → x j = y j) ↔ ∀ j ∉ S, x j = y j := by
      simp [S, Finset.mem_singleton]
    by_cases h : ∀ j, j ≠ l → x j = y j
    · simp only [eq_true h, ↓reduceIte, eq_true (hiff.mp h)]
    · simp only [eq_false h, ↓reduceIte, eq_false (mt hiff.mpr h)]
  have hle : ‖Matrix.toEuclideanCLM (n := Fin n → Fin 2) (𝕜 := ℂ) (pauliLift l i)‖ ≤
      1 / Real.sqrt 2 := by
    have h1 := opNorm_toEuclideanCLM_embedOn_le S (Matrix.piKronecker fun _ : S ↦ scaledPauli i)
    rw [← heq] at h1
    let e : (S → Fin 2) ≃ Fin 2 :=
      { toFun := fun f ↦ f ⟨l, Finset.mem_singleton_self l⟩
        invFun := fun a _ ↦ a
        left_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by
          obtain rfl := Finset.mem_singleton.mp hj; rfl
        right_inv := fun _ ↦ rfl }
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
    have hsub : (Matrix.piKronecker fun _ : S ↦ scaledPauli i) = (scaledPauli i).submatrix e e := by
      ext u v
      simp only [Matrix.piKronecker_apply, submatrix_apply]
      rw [Finset.prod_eq_single ⟨l, Finset.mem_singleton_self l⟩]
      · rfl
      · intro b _ hb; exact False.elim (hb (Subsingleton.elim b _))
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hconj : Matrix.toEuclideanCLM (n := S → Fin 2) (𝕜 := ℂ)
        (Matrix.piKronecker fun _ : S ↦ scaledPauli i) =
        (U.symm.toContinuousLinearEquiv : _ →L[ℂ] _).comp
          ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (scaledPauli i)).comp
            (U.toContinuousLinearEquiv : _ →L[ℂ] _)) := by
      ext v p
      simp only [ContinuousLinearMap.comp_apply, U, LinearIsometryEquiv.piLpCongrLeft_symm,
        Matrix.toEuclideanCLM_apply_apply, hsub, submatrix_apply]
      change ∑ q, scaledPauli i (e p) (e q) * v.ofLp q =
        ∑ a : Fin 2, scaledPauli i (e p) a * v.ofLp (e.symm a)
      exact Fintype.sum_equiv e _ _ fun q ↦ by simp
    rw [hconj, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,
      opNorm_toEuclideanCLM_scaledPauli] at h1
    exact h1
  apply le_antisymm hle
  let u₀ : Fin n → Fin 2 := fun _ ↦ 0
  let v₀ : EuclideanSpace ℂ (Fin n → Fin 2) := EuclideanSpace.single u₀ 1
  have hv0 : ‖v₀‖ = 1 := by simp [v₀]
  have hbd := ContinuousLinearMap.le_opNorm
    (Matrix.toEuclideanCLM (n := Fin n → Fin 2) (𝕜 := ℂ) (pauliLift l i)) v₀
  rw [hv0, mul_one] at hbd
  have hcol : ‖Matrix.toEuclideanCLM (n := Fin n → Fin 2) (𝕜 := ℂ) (pauliLift l i) v₀‖ =
      1 / Real.sqrt 2 := by
    have hsq : ‖Matrix.toEuclideanCLM (n := Fin n → Fin 2) (𝕜 := ℂ) (pauliLift l i) v₀‖ ^ 2 =
        (1 / Real.sqrt 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hentry : ∀ x : Fin n → Fin 2,
          (Matrix.toEuclideanCLM (n := Fin n → Fin 2) (𝕜 := ℂ) (pauliLift l i) v₀).ofLp x =
            if ∀ j, j ≠ l → x j = 0 then scaledPauli i (x l) 0 else 0 := fun x ↦ by
        simp only [Matrix.toEuclideanCLM_apply_apply]
        change ∑ y, pauliLift l i x y * v₀.ofLp y = _
        rw [Finset.sum_eq_single u₀]
        · have hv0u : v₀.ofLp u₀ = 1 := by
            simp [v₀]
          simp [pauliLift_apply, hv0u, u₀]
        · intro y _ hy
          have hv0y : v₀.ofLp y = 0 := by
            simp [v₀, hy]
          simp [hv0y]
        · intro h; exact False.elim (h (Finset.mem_univ u₀))
      simp_rw [hentry]
      let f : Fin 2 → (Fin n → Fin 2) := fun a ↦ Function.update u₀ l a
      have hf_inj : Function.Injective f := fun a b h ↦ by simpa [f] using congrFun h l
      have hsupp : ∀ x : Fin n → Fin 2, x ∉ Set.range f →
          ‖if ∀ j, j ≠ l → x j = 0 then scaledPauli i (x l) 0 else 0‖ ^ 2 = 0 := fun x hx ↦ by
        have hnot : ¬ ∀ j, j ≠ l → x j = 0 := fun hall ↦ hx ⟨x l, funext fun j ↦ by
          by_cases hjl : j = l
          · subst hjl; simp [f]
          · simp [f, u₀, hjl, hall j hjl]⟩
        simp [eq_false hnot]
      have hsum_range :
          ∑ x : Fin n → Fin 2,
            ‖if ∀ j, j ≠ l → x j = 0 then scaledPauli i (x l) 0 else 0‖ ^ 2 =
            ∑ a : Fin 2, ‖scaledPauli i a 0‖ ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.image f Finset.univ))]
        · rw [Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hfa : ∀ j, j ≠ l → f a j = 0 := fun j hj ↦ by simp [f, hj, u₀]
          have hfl : f a l = a := by simp [f]
          simp [eq_true hfa, hfl]
        · intro x _ hx
          exact hsupp x (by simpa [Finset.mem_image] using hx)
      rw [hsum_range, Fin.sum_univ_two]
      fin_cases i <;>
        simp [scaledPauli_apply, pauliUnscaled_zero, pauliUnscaled_one, pauliUnscaled_two,
          pauliUnscaled_three, pauliAxis_zero, pauliAxis_one, pauliAxis_two]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin n → Fin 2) (𝕜 := ℂ) (pauliLift l i) v₀),
      show (0 : ℝ) ≤ 1 / Real.sqrt 2 by positivity]
  rwa [hcol] at hbd

end EmbedOn

/-! ### 3. Site-splitting subsets and subsystem Pauli completeness -/

section SiteSplitting

/-- Prefix qubit site set `{l : Fin n | l < c}`. -/
def prefixSites (n c : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun l : Fin n ↦ l.1 < c

/-- Suffix qubit site set `{l : Fin n | c ≤ l}`. -/
def suffixSites (n c : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun l : Fin n ↦ c ≤ l.1

@[simp]
theorem mem_prefixSites {n c : ℕ} {l : Fin n} : l ∈ prefixSites n c ↔ l.1 < c := by
  simp [prefixSites]

@[simp]
theorem mem_suffixSites {n c : ℕ} {l : Fin n} : l ∈ suffixSites n c ↔ c ≤ l.1 := by
  simp [suffixSites]

theorem disjoint_prefixSites_suffixSites {n c₁ c₂ : ℕ} (h : c₁ ≤ c₂) :
    Disjoint (prefixSites n c₁) (suffixSites n c₂) :=
  Finset.disjoint_left.mpr fun l hl1 hl2 ↦ by
    simp only [mem_prefixSites] at hl1
    simp only [mem_suffixSites] at hl2
    omega

/-- Embedding a Kronecker product over subsystem `S` equals a full `n`-qubit `piKronecker`
padded with `1` outside `S`. -/
theorem embedOn_piKronecker {n : ℕ} (S : Finset (Fin n))
    (M : S → Matrix (Fin 2) (Fin 2) ℂ) :
    embedOn S (Matrix.piKronecker M) =
      Matrix.piKronecker fun l : Fin n ↦ if hl : l ∈ S then M ⟨l, hl⟩ else 1 := by
  classical
  ext x y
  simp only [embedOn_apply, Matrix.piKronecker_apply]
  by_cases h : ∀ l ∉ S, x l = y l
  · simp only [eq_true h, ↓reduceIte]
    have hprod_compl :
        (∏ l ∈ (Finset.univ : Finset (Fin n)) \ S,
          (if hl : l ∈ S then M ⟨l, hl⟩ else 1) (x l) (y l)) = 1 := by
      refine Finset.prod_eq_one fun l hl ↦ ?_
      have hnS : l ∉ S := (Finset.mem_sdiff.mp hl).2
      simp [hnS, h l hnS, Matrix.one_apply]
    rw [← Finset.prod_sdiff (Finset.subset_univ S), hprod_compl, one_mul]
    rw [Finset.prod_subtype S (fun _ ↦ Iff.rfl)
      (fun l ↦ (if hl : l ∈ S then M ⟨l, hl⟩ else 1) (x l) (y l))]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    simp [l.2]
  · simp only [eq_false h, ↓reduceIte]
    push Not at h
    obtain ⟨l₀, hl₀, hne⟩ := h
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
    simp [hl₀, hne]

/-- Product of a prefix embedded Pauli string, a middle single-site `pauliLift`, and a suffix
embedded Pauli string equals the global `pauliString`. -/
theorem embedOn_prefix_mul_pauliLift_mul_embedOn_suffix {n : ℕ} (k : Fin n)
    (iL : prefixSites n k.1 → Fin 4) (ik : Fin 4)
    (iR : suffixSites n (k.1 + 1) → Fin 4) :
    embedOn (prefixSites n k.1) (Matrix.piKronecker fun l ↦ scaledPauli (iL l)) *
        pauliLift k ik *
        embedOn (suffixSites n (k.1 + 1)) (Matrix.piKronecker fun l ↦ scaledPauli (iR l)) =
      pauliString n (fun l ↦
        if hL : l ∈ prefixSites n k.1 then iL ⟨l, hL⟩
        else if hR : l ∈ suffixSites n (k.1 + 1) then iR ⟨l, hR⟩
        else ik) := by
  have hL : embedOn (prefixSites n k.1) (Matrix.piKronecker fun l ↦ scaledPauli (iL l)) =
      Matrix.piKronecker fun l ↦
        if h : l ∈ prefixSites n k.1 then scaledPauli (iL ⟨l, h⟩) else 1 :=
    embedOn_piKronecker _ _
  have hR : embedOn (suffixSites n (k.1 + 1)) (Matrix.piKronecker fun l ↦ scaledPauli (iR l)) =
      Matrix.piKronecker fun l ↦
        if h : l ∈ suffixSites n (k.1 + 1) then scaledPauli (iR ⟨l, h⟩) else 1 :=
    embedOn_piKronecker _ _
  have hM : pauliLift k ik =
      Matrix.piKronecker fun l ↦ if l = k then scaledPauli ik else 1 := by
    ext x y
    simp only [pauliLift_apply, Matrix.piKronecker_apply]
    by_cases h : ∀ l, l ≠ k → x l = y l
    · simp only [eq_true h, ↓reduceIte]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have h1 : (∏ l ∈ Finset.univ.erase k,
          (if l = k then scaledPauli ik else 1) (x l) (y l)) = 1 := by
        refine Finset.prod_eq_one fun l hl ↦ ?_
        have hne : l ≠ k := (Finset.mem_erase.mp hl).1
        simp [hne, h l hne, Matrix.one_apply]
      simp [h1]
    · simp only [eq_false h, ↓reduceIte]
      push Not at h
      obtain ⟨l₀, hl₀, hne⟩ := h
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
      simp [hl₀, hne]
  rw [hL, hM, hR, Matrix.piKronecker_mul, Matrix.piKronecker_mul, pauliString_def]
  congr 1
  funext l
  by_cases hl : l.1 < k.1
  · have hne : l ≠ k := fun heq ↦ by subst heq; omega
    have hnR : ¬ k.1 + 1 ≤ l.1 := by omega
    simp [hl, hne, hnR]
  · by_cases hlk : l = k
    · subst hlk; simp [show ¬ l.1 + 1 ≤ l.1 by omega]
    · have hgt : k.1 + 1 ≤ l.1 := by have : l.1 ≠ k.1 := fun h ↦ hlk (Fin.ext h); omega
      simp [hl, hlk, hgt]

/-- Product of a prefix embedded Pauli string and a complementary suffix embedded Pauli string
across cut `c` equals the global `pauliString`. -/
theorem embedOn_prefix_mul_embedOn_suffix {n : ℕ} (c : ℕ)
    (iL : prefixSites n c → Fin 4) (iR : suffixSites n c → Fin 4) :
    embedOn (prefixSites n c) (Matrix.piKronecker fun l ↦ scaledPauli (iL l)) *
        embedOn (suffixSites n c) (Matrix.piKronecker fun l ↦ scaledPauli (iR l)) =
      pauliString n (fun l ↦
        if hL : l ∈ prefixSites n c then iL ⟨l, hL⟩
        else iR ⟨l, mem_suffixSites.mpr (Nat.le_of_not_lt (mem_prefixSites.not.mp hL))⟩) := by
  rw [embedOn_piKronecker, embedOn_piKronecker, Matrix.piKronecker_mul, pauliString_def]
  congr 1
  funext l
  by_cases hl : l.1 < c
  · have hnR : ¬ c ≤ l.1 := by omega
    simp [hl, hnR]
  · have hR : c ≤ l.1 := Nat.le_of_not_lt hl
    simp [hl, hR]

/-- Completeness of `piKronecker` scaled Pauli strings on an arbitrary finite subset `S ⊆ Fin n`. -/
theorem eq_sum_trace_mul_piKronecker_scaledPauli {n : ℕ} (S : Finset (Fin n))
    (A : Matrix (S → Fin 2) (S → Fin 2) ℂ) :
    ∑ i : S → Fin 4,
      (A * Matrix.piKronecker fun l ↦ scaledPauli (i l)).trace •
        Matrix.piKronecker (fun l ↦ scaledPauli (i l)) = A := by
  let e : (Fin S.card → Fin 2) ≃ (S → Fin 2) :=
    Equiv.piCongrLeft' (fun _ ↦ Fin 2) S.equivFin.symm
  let e4 : (S → Fin 4) ≃ (Fin S.card → Fin 4) :=
    Equiv.piCongrLeft (fun _ ↦ Fin 4) S.equivFin
  let A' : Matrix (Fin S.card → Fin 2) (Fin S.card → Fin 2) ℂ := A.submatrix e e
  have hA' := eq_sum_trace_mul_pauliString S.card A'
  have hkron : ∀ (i : S → Fin 4),
      (Matrix.piKronecker fun l : S ↦ scaledPauli (i l)).submatrix e e =
        pauliString S.card (e4 i) := fun i ↦ by
    ext x y
    simp only [submatrix_apply, Matrix.piKronecker_apply, pauliString_apply]
    exact Fintype.prod_equiv S.equivFin
      (fun l ↦ scaledPauli (i l) (e x l) (e y l))
      (fun k ↦ scaledPauli (e4 i k) (x k) (y k)) fun l ↦ by
      have he1 : e x l = x (S.equivFin l) := by simp [e, Equiv.piCongrLeft']
      have he2 : e y l = y (S.equivFin l) := by simp [e, Equiv.piCongrLeft']
      have he4 : e4 i (S.equivFin l) = i l := by simp [e4]
      rw [he1, he2, he4]
  have htr_sub : ∀ M : Matrix (S → Fin 2) (S → Fin 2) ℂ, (M.submatrix e e).trace = M.trace :=
    fun M ↦ by
      simp only [Matrix.trace, Matrix.diag_apply, submatrix_apply]
      exact Equiv.sum_comp e (fun x ↦ M x x)
  have htr_eq : ∀ i : S → Fin 4,
      (A * Matrix.piKronecker fun l ↦ scaledPauli (i l)).trace =
        (A' * pauliString S.card (e4 i)).trace := fun i ↦ by
    rw [← hkron i, ← htr_sub (A * Matrix.piKronecker fun l ↦ scaledPauli (i l)),
      Matrix.submatrix_mul_equiv]
  have hsum' : (∑ i : S → Fin 4,
      ((A * Matrix.piKronecker fun l ↦ scaledPauli (i l)).trace •
        Matrix.piKronecker (fun l ↦ scaledPauli (i l)))).submatrix e e = A.submatrix e e := by
    have hsub_sum : ∀ f : (S → Fin 4) → Matrix (S → Fin 2) (S → Fin 2) ℂ,
        (∑ i : S → Fin 4, f i).submatrix e e = ∑ i : S → Fin 4, (f i).submatrix e e :=
      fun f ↦ by ext a b; simp [Matrix.sum_apply]
    rw [hsub_sum]
    have hterm : ∑ i : S → Fin 4,
        ((A * Matrix.piKronecker fun l ↦ scaledPauli (i l)).trace •
          Matrix.piKronecker (fun l ↦ scaledPauli (i l))).submatrix e e =
        ∑ i : S → Fin 4,
          (A' * pauliString S.card (e4 i)).trace • pauliString S.card (e4 i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← htr_eq i, ← hkron i]
      ext a b
      simp
    rw [hterm]
    exact (Fintype.sum_equiv e4 _ _ fun _ ↦ rfl).trans hA'
  exact (Matrix.submatrix_injective e.surjective e.surjective) hsum'

end SiteSplitting

end Papers.arxiv_2512_03333
